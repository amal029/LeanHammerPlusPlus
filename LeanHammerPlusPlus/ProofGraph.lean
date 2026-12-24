import Lean.Util.CollectLevelParams
import LeanHammerPlusPlus.Generalize
import LeanHammerPlusPlus.Planner.Needs

/-! Stage 2. Forward propagation of checked proofs within a single theorem. -/
open Lean Meta
namespace LeanHammerPlusPlus.ProofGraph

/-- IDs are stable within one proof search. No branch metavariable may enter
    the graph. A node is a closed telescope including the local hypotheses. -/
structure Node where
  type : Expr
  proof : Option Expr := none
  source : Option Nat := none
  parents : Array Nat := #[]
  alternatives : Array Nat := #[]
  blocked : Bool := false
  deriving Inhabited

structure Edge where
  parent : Nat
  children : Array Nat
  -- A closed term of type child₁ → ... → childₙ → parent.
  recipe : Expr
  via : String
  routes : Planner.Family (children.size+1)
  deriving Inhabited

structure State where
  ids : Std.HashMap Expr Nat := {}
  nodes : Array Node := #[]
  plans : Array Edge := #[]
  serial : Nat := 0
  propagated : Nat := 0

/-- Transmit only a closed obligation and its validated specialization. The
    Hammer task owns its own local context, proof state and environment. -/
structure CutRequest where
  id : Nat
  edge : Nat
  priority : Nat
  statement : Expr
  target : Expr
  recipe : Expr

abbrev CutMailbox := Std.Mutex (Option CutRequest)
initialize cutMailboxExt : EnvExtension (Option CutMailbox) ←
  registerEnvExtension (pure none) (asyncMode := .local)

structure Control where
  structural : Std.HashMap Nat Nat := {}
  noImports : Bool := false
  offered : Std.HashSet Nat := {}
  banned : Std.HashSet Nat := {}
  compared : Std.HashSet Nat := {}
  expanded : Std.HashSet Nat := {}
  attempts : Std.HashMap Nat (Nat × Nat) := {}
  picks : Nat := 0
  ticks : Nat := 0
  spent : Nat := 0
  samples : Nat := 0
  cached : Option (Nat × Nat × Nat × Nat × List (List Nat)) := none
  ranking : Array Nat := #[]
  pending : List Nat := []
  specialistQueue : Array Nat := #[]
  forwarded : Std.HashSet Nat := {}
  busy : Bool := false
  specialistMs : Nat := 0
  specialistCalls : Nat := 0
  innerDeadline : Nat := 0
  discovered : Array Name := #[]
  deriving Inhabited

structure Store where
  stage : Nat
  control : IO.Ref Control
  state : IO.Ref State
  clock : Nat
  trace : Option IO.FS.Handle
  dir : Option System.FilePath

def create : IO Store := do
  let trace ← match ← IO.getEnv "HAMMERPP_GRAPH" with
    | some f => some <$> IO.FS.Handle.mk f .append
    | none => pure none
  let dir := (← IO.getEnv "HAMMERPP_GRAPH_PROOFS").map System.FilePath.mk
  let stage := 9
  return ⟨stage, ← IO.mkRef {}, ← IO.mkRef {}, ← IO.monoMsNow, trace, dir⟩

/-- One monotonic deadline per tactic call, local to the elaboration task.
    An unrelated declaration being elaborated concurrently has its own options. -/
def searchStop (fallback : Nat) : MetaM Nat := do
  return min fallback ((← getOptions).get `hammerPlusPlus.deadlineMs fallback)

def Store.log (s : Store) (tag : String) (fields : List (String × Json) := []) : MetaM Unit := do
  if tag == "candidate" then
    if let some (_,v) := fields.find? (·.1 == "id") then
      if let .ok i := v.getNat? then
        s.control.modify fun c => {c with offered := c.offered.insert i}
  let some h := s.trace | return
  let msg := Json.mkObj ([("event",toJson tag),("ms",toJson ((← IO.monoMsNow)-s.clock))] ++ fields)
  h.putStrLn msg.compress
  h.flush

private def closed (t : Expr) : Bool := !t.hasFVar && !t.hasMVar && !t.hasLooseBVars && !t.hasSorry

def Store.intern (s : Store) (type : Expr) (role : String) : MetaM Nat := do
  let st ← s.state.get
  if let some id := st.ids[type]? then return id
  unless closed type do throwError "proof graph expects a closed schema"
  let id := st.nodes.size
  s.state.set {st with ids := st.ids.insert type id, nodes := st.nodes.push {type}}
  s.log "node" [("id",toJson id),("role",toJson role),("fingerprint",toJson (hash type).toNat),("type",toJson (← ppExpr type).pretty)]
  return id

structure Instance where
  id : Nat
  schema : Schema
  original : Expr

/-- Include proof locals, notably induction hypotheses, even when the goal
    type doesn't syntactically mention them. Keep all their type dependencies. -/
def Store.generalize (s : Store) (g : MVarId) (role : String) : MetaM Instance :=
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let mut support := #[]
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) then support := support.push d.toExpr
    let schema ← abstractGap t support
    let id ← s.intern schema.type role
    return ⟨id, schema, t⟩

private def validate (t p : Expr) : MetaM Unit := withoutModifyingState do
  unless closed p && closed t do throwError "escaped local, metavariable or sorry"
  withLCtx {} #[] do
    check p
    unless ← isDefEq (← inferType p) t do throwError "graph proof type mismatch"

/-- Save a standalone proof or implication without inserting it as an axiom
    or changing the visible theorem environment. Each file has its own closure. -/
private def archive (s : Store) (label : Name) (type proof : Expr) : MetaM Unit := do
  let some dir := s.dir | return
  let env ← getEnv
  let levels := ((Lean.collectLevelParams {} type).collect proof).params.toList
  let th : ConstantInfo := .thmInfo { name := label, levelParams := levels, type, value := proof }
  let mut constants := #[th]
  let mut stack := type.getUsedConstants ++ proof.getUsedConstants
  let mut seen : Std.HashSet Name := {}
  while !stack.isEmpty do
    let k := stack.back!
    stack := stack.pop
    if seen.contains k || (env.getModuleIdxFor? k).isSome then continue
    seen := seen.insert k
    let some info := env.find? k | throwError "missing graph dependency {k}"
    constants := constants.push info
    stack := stack ++ info.type.getUsedConstants
    if let some v := info.value? (allowOpaque := true) then stack := stack ++ v.getUsedConstants
  let data : ModuleData := { isModule := false, imports := env.header.imports, constNames := constants.map (·.name), constants, extraConstNames := #[], entries := #[] }
  let file := dir / (label.toString ++ ".olean")
  let tmp := file.addExtension "tmp"
  saveModuleData tmp label data
  IO.FS.rename tmp file


/-- Read the current snapshot as the finite graph of Group E. No decisions
    depend on this projection. Checked evidence stays separate from topology. -/
def State.snapshot (st : State) : Option (Planner.Graph st.nodes.size) :=
  let id? (i : Nat) : Option (Planner.Node st.nodes.size) :=
    if h : i < st.nodes.size then some ⟨i,h⟩ else none
  st.plans.toList.mapM fun e => do
    return ⟨← id? e.parent, ← e.children.toList.mapM id?⟩

/-- Each immutable implication has its own fixed graph. Slot zero denotes the
parent and slots 1 through k denote its ordered premises. Repeated children
can fill several slots. Adding another implication starts another cache. -/
def initial (arity : Nat) : Planner.Family (arity+1) :=
  let slots := (List.finRange arity).map Fin.succ
  -- One AND edge has exactly one minimal support: every premise slot.
  -- Computing a fixed point for each edge repeats the same work on every
  -- case split. Keep the existing E5 update and proof checks unchanged.
  [Planner.Mask.ofList slots]

/-- E5 on a fixed implication with a fixed universe of premise slots.
    Only checked children enter B. No global frontier is kept across edits. -/
def learn (arity : Nat) (routes : Planner.Family (arity+1)) (supplied : List Nat) :
    Planner.Family (arity+1) :=
  let slots := (List.finRange arity).filter fun i => supplied.contains i.val
  Planner.update routes (Planner.Mask.ofList (slots.map Fin.succ))

private def markOne (s : Store) (id : Nat) (p : Expr) (why : String)
    (fromEdge : Option Nat := none) : MetaM Bool := do
  let st ← s.state.get
  let n := st.nodes[id]!
  if n.proof.isSome then return false
  validate n.type p
  archive s (.str `GraphEvidence s!"node{id}") n.type p
  s.state.set {st with nodes := st.nodes.set! id {n with proof := some p, source := fromEdge}, serial := st.serial + 1, propagated := st.propagated + (if fromEdge.isSome then 1 else 0)}
  s.control.modify fun c => {c with pending := id :: c.pending}
  s.log "proved" [("id",toJson id),("via",toJson why),("source",toJson fromEdge)]
  return true

/-- A checked edge may arrive before or after its children. A new proof wakes
all waiting parents, including alternatives in discarded tactic branches.
E1 licenses reconstruction from a complete support. The actual Lean term
must still validate against the parent in the current environment. -/
private def propagate (s : Store) (seeds : Array Nat) : MetaM Unit := do
  let mut queue := seeds
  let mut pos := 0
  while pos < queue.size do
    let key := queue[pos]!
    pos := pos + 1
    let st ← s.state.get
    let e := st.plans[key]!
    if st.nodes[e.parent]!.proof.isSome then continue
    let supplied := (List.range e.children.size).filter fun i =>
      st.nodes[e.children[i]!]!.proof.isSome
    let routes := learn e.children.size e.routes supplied
    let next := {e with routes}
    s.state.set {st with plans := st.plans.set! key next}
    let remaining := (routes.head?.map fun r => r.toList.length).getD (e.children.size+1)
    s.log "update" [("edge",toJson key),("parent",toJson e.parent),("missing",toJson remaining)]
    unless remaining == 0 do continue
    let args := e.children.filterMap fun i => st.nodes[i]!.proof
    unless args.size == e.children.size do
      s.log "invariantFailure" [("edge",toJson key)]
      continue
    try
      if ← markOne s e.parent (mkAppN e.recipe args) "propagation" (some key) then
        s.log "fire" [("edge",toJson key),("parent",toJson e.parent),("via",toJson e.via)]
        queue := queue ++ st.nodes[e.parent]!.parents
    catch ex =>
      s.log "stale" [("edge",toJson key), ("detail",toJson ((← ex.toMessageData.toString).take 180).toString)]

def mark (s : Store) (id : Nat) (p : Expr) (why : String) : MetaM Unit := do
  if ← markOne s id p why then propagate s (← s.state.get).nodes[id]!.parents

def Store.connect (s : Store) (parent : Nat) (children : Array Nat) (recipe : Expr)
    (via : String) : MetaM Unit := do
  let st ← s.state.get
  let n := st.nodes[parent]!
  if children.isEmpty || children.contains parent then
    s.log "redundant" [("parent",toJson parent),("via",toJson via)]
    return
  if n.alternatives.any (fun i => st.plans[i]!.children == children) then
    s.log "duplicate" [("parent",toJson parent),("via",toJson via)]
    return
  let mut expected := n.type
  for c in children.reverse do expected ← mkArrow st.nodes[c]!.type expected
  validate expected recipe
  let i := st.plans.size
  archive s (.str `GraphEvidence s!"edge{i}") expected recipe
  let mut nodes := st.nodes.set! parent {n with alternatives := n.alternatives.push i}
  for c in children do
    let prev := nodes[c]!
    if !prev.parents.contains i then nodes := nodes.set! c {prev with parents := prev.parents.push i}
  s.state.set {st with nodes, plans := st.plans.push ⟨parent,children,recipe,via,initial children.size⟩}
  s.log "plan" [("edge",toJson i),("parent",toJson parent),("children",toJson children),("via",toJson via)]
  propagate s #[i]

/-- Record a real Lean refinement as an AND edge. A second refinement of
    the same parent is an OR alternative. Sibling-dependent holes are deferred
    until their types are determined, never generalized as arbitrary data. -/
def Store.capture (s : Store) (g : MVarId) (pending : List MVarId) (rule : String) :
    MetaM Unit := do
  if pending.isEmpty then return
  try
    let (parent,children,recipe) ← withoutModifyingState do
      let parent ← s.generalize g "parent"
      let mut holes : Array Expr := #[]
      let mut types : Array Expr := #[]
      let mut children := #[]
      for child in pending do
        if ← child.isAssigned then continue
        let link ← s.generalize child "child"
        -- Lean only reduces delayed recursor assignments for ground terms.
        -- Use fresh local proof variables inside this saved state. Abstract
        -- them all before validating the implication in an empty context.
        let hole ← child.withContext do
          withLocalDeclD .anonymous link.schema.type fun var => do
            child.assign (← link.schema.instantiate var link.original)
            return var
        holes := holes.push hole
        types := types.push link.schema.type
        children := children.push link.id
      let body ← instantiateMVars (mkMVar g)
      let p ← g.withContext <| mkLambdaFVars parent.schema.arguments body
      let mut fn := p.abstract holes
      for t in types.reverse do fn := mkLambda .anonymous .default t fn
      return (parent.id,children,fn)
    s.connect parent children recipe rule
  catch ex =>
    s.log "deferred" [("rule",toJson rule),("detail",toJson ((← ex.toMessageData.toString).take 145).toString)]


initialize ext : EnvExtension (Option Store) ←
  registerEnvExtension (pure none) (asyncMode := .local)

/-- Every observed assignment and temporary local declaration is rolled back.
    Never allow a diagnostic error to select another search branch. -/
def observe (rule : String) (read : Store → MetaM Unit) : MetaM Unit := do
  let some s := ext.getState (← getEnv) | return
  try
    withoutModifyingState (read s)
  catch ex =>
    try
      s.log "deferred" [("rule",toJson rule),("detail",toJson ((← ex.toMessageData.toString).take 200).toString)]
    catch _ => pure ()

def beginTrace (goals : List MVarId) : MetaM Unit := do
  try
    let s ← create
    modifyEnv fun e => ext.setState e (some s)
    for g in goals do
      observe "target" fun store => do
        let i ← store.generalize g "target"
        store.log "root" [("id", toJson i.id)]
  catch _ => pure ()

def proposal (type : Expr) (origin : String) (item : Nat) : MetaM Unit :=
  observe "proposal" fun s => do
    let i ← s.intern type "conjecture"
    s.log "candidate" [("id",toJson i),("item",toJson item),("origin",toJson origin)]

def visit (g : MVarId) (depth : Nat) (via : String) : MetaM Unit :=
  observe "visit" fun s => do
    let ref ← s.generalize g "obligation"
    s.log "visit" [("id",toJson ref.id),("depth",toJson depth),("via",toJson via),
      ("arguments",toJson ref.schema.arguments.size)]

def refinement (g : MVarId) (children : List MVarId) (via : String) : MetaM Unit := do
  if children.isEmpty || children == [g] then return
  observe via fun s => s.capture g children via

def solved (g : MVarId) (rule : String) : MetaM Unit :=
  observe rule fun s => do
    if !(← g.isAssigned) then return
    let ref ← s.generalize g "solved"
    if (← s.state.get).nodes[ref.id]!.proof.isSome then return
    let p ← instantiateMVars (mkMVar g)
    let term ← g.withContext <| mkLambdaFVars ref.schema.arguments p
    let term ← if term.hasFVar then
      g.withContext <| zetaDeltaFVars term (Lean.collectFVars {} term).fvarSet.toArray
    else pure term
    mark s ref.id term rule

def blocked (g : MVarId) (depth : Nat) : MetaM Unit :=
  observe "blocked" fun s => do
    let ref ← s.generalize g "blocked"
    s.log "blocked" [("id",toJson ref.id),("depth",toJson depth)]

def report : MetaM Unit :=
  observe "report" fun s => do
    let st ← s.state.get
    let some rules := st.snapshot | throwError "invalid graph endpoint"
    s.log "summary" [("nodes",toJson st.nodes.size),("plans",toJson rules.length),
      ("proved",toJson st.serial)]


/-- Only the conclusion of a fully discharged implication can shortcut the
live search. A raw conjecture or isolated fact never changes the schedule.
Recover the exact local telescope and revalidate after any backtracking. -/
abbrev Lookup := MVarId → String → MetaM Bool
initialize lookupExt : EnvExtension (Option Lookup) ←
  registerEnvExtension (pure none) (asyncMode := .local)

def useReady (g : MVarId) (site : String) : MetaM Bool := do
  let some s := ext.getState (← getEnv) | return false
  let st ← s.state.get
  if ← g.isAssigned then return false
  if let some lookup := lookupExt.getState (← getEnv) then
    if ← lookup g site then return true
  if st.propagated == 0 then return false
  try
    let found ← withoutModifyingState do
      g.withContext do
        let t ← instantiateMVars (← g.getType)
        if t.hasMVar || !(← isProp t) then return none
        let mut support := #[]
        for d in ← getLCtx do
          if !d.isImplementationDetail && (← isProp d.type) then support := support.push d.toExpr
        let schema ← abstractGap t support
        let some id := st.ids[schema.type]? | return none
        let some key := st.nodes[id]!.source | return none
        let some p := st.nodes[id]!.proof | return none
        validate schema.type p
        let q ← schema.instantiate p t
        check q
        if q.hasMVar || q.hasSorry then return none
        unless ← isDefEq (← inferType q) t do return none
        return some (id,key,q)
    let some (id,key,q) := found | return false
    s.log "consume" [("id",toJson id),("edge",toJson key),("site",toJson site)]
    g.assign q
    return true
  catch ex =>
    s.log "lookupDeferred" [("site",toJson site),("detail",toJson ((← ex.toMessageData.toString).take 140).toString)]
    return false

end LeanHammerPlusPlus.ProofGraph
