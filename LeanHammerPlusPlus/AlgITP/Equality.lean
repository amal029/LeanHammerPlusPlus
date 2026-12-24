import Lean
import LeanHammerPlusPlus.ProofGraph

open Lean Meta

namespace LeanHammerPlusPlus.AlgITP

/-- The recursive frontend installs this handler only in the planner's branch.
    Core search stays independent of the solver used for leaf obligations. -/
abbrev ObligationHandler :=
  String → String → Nat → MVarId → Array Name → Nat → Elab.Tactic.TacticM Bool

initialize obligationExt : EnvExtension (Option ObligationHandler) ←
  registerEnvExtension (pure none) (asyncMode := .local)

def dispatchObligation (kind origin : String) (depth : Nat) (goal : MVarId)
    (rules : Array Name := #[]) (untilMs := 0) : Elab.Tactic.TacticM Bool := do
  let some handler := obligationExt.getState (← getEnv) | return false
  handler kind origin depth goal rules untilMs

/-- Limits on the term domain and the passes over instantiated equations. -/
structure EqualityLimits where
  terms : Nat := 52
  rounds : Nat := 12
  matchLimit : Nat := 4000
  reverse : Bool := false
  -- Stop expanding early enough to extract proofs and residuals from the live domain.
  work : Nat := 12000
  neighbors : Nat := 5
  induction : Bool := false
  deriving Inhabited

structure EqualityBridge where
  left : Expr
  right : Expr
  fromLeft : Expr
  fromRight : Expr

structure EqualityResult where
  proof : Option Expr
  residuals : Array (Expr × Expr)
  bridges : Array EqualityBridge
  terms : Array Expr
  definitionEquations : Array Name
  blockers : Std.HashMap FVarId Nat
  matchCount : Nat
  merges : Nat
  stop : String
  requests : Nat
  specializations : Array Name

private structure Link where
  parent : Nat
  proof : Option Expr := none
  weight : Nat := 1
  deriving Inhabited

private structure Domain where
  limits : EqualityLimits
  deadline : Nat
  terms : Array Expr := #[]
  slots : Std.HashMap Expr Nat := {}
  links : Array Link := #[]
  matchCount : Nat := 0
  merges : Nat := 0
  untilWork : Nat := 0
  requests : Nat := 0
  used : Array Name := #[]

private abbrev SearchM := StateRefT Domain MetaM

private def stopReason (s : Domain) : MetaM String := do
  if s.matchCount >= s.limits.matchLimit then return "matches"
  if (← IO.monoMsNow) >= s.deadline then return "time"
  if (← IO.getNumHeartbeats) >= s.untilWork then return "work"
  return if s.terms.size >= s.limits.terms then "terms" else "saturated"

private def withinBudget : SearchM Bool := do
  let s ← get
  return s.matchCount < s.limits.matchLimit && (← IO.monoMsNow) < s.deadline &&
    (← IO.getNumHeartbeats) < s.untilWork

/-- Only a single tactic invocation installs this channel. The closed declaration
    and its fresh dependencies are independent of the sending tactic's state. -/
structure SharedHelper where
  name : Name
  constants : Array ConstantInfo
  whenMs : Nat

abbrev Exchange := Std.Mutex (Array SharedHelper)

initialize exchangeExt : EnvExtension (Option Exchange) ←
  registerEnvExtension (pure none) (asyncMode := .local)

/-- Capture each closed helper independently of whether its enclosing tactic succeeds.
    Export exactly its fresh dependency closure for an independent Lean replay. -/
def archiveHelper (name : Name) (branchOnly := false) : MetaM Unit := do
  let env ← getEnv
  let chan := exchangeExt.getState env
  let dir? ← IO.getEnv "HAMMERPP_HELPERS"
  -- Publish to the live graph even when file export and Hammer are disabled.
  if dir?.isNone && chan.isNone && (ProofGraph.ext.getState env).isNone then return
  let mut todo := #[name]
  let mut constants := #[]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let key := todo.back!
    todo := todo.pop
    if seen.contains key || (env.getModuleIdxFor? key).isSome then continue
    seen := seen.insert key
    let some info := env.find? key | throwError "missing dependency {key}"
    constants := constants.push info
    todo := todo ++ info.type.getUsedConstants
    if let some v := info.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
  if let some chan := chan then
    let ticket : SharedHelper := ⟨name, constants, ← IO.monoMsNow⟩
    unless branchOnly do chan.atomically (modify (·.push ticket))
    if let some file ← IO.getEnv "HAMMERPP_PUBLICATIONS" then
      let h ← IO.FS.Handle.mk file .append
      h.putStrLn (Json.mkObj [("name", toJson name.toString), ("at_ms", toJson ticket.whenMs),
        ("closure", toJson (constants.map (·.name.toString)))]).compress
      h.flush
  if let some dir := dir? then
    let data : ModuleData := {
      isModule := false, imports := env.header.imports,
      constNames := constants.map (·.name), constants, extraConstNames := #[], entries := #[] }
    let file := (System.FilePath.mk dir) / (name.toString ++ ".olean")
    let tmp := file.addExtension "tmp"
    saveModuleData tmp name data
    IO.FS.rename tmp file
  ProofGraph.observe "published" fun s => do
    let c ← getConstInfo name
    let i ← s.intern c.type "helper"
    s.control.modify fun v => {v with discovered:=v.discovered.push name}
    s.log "helper" [("id", toJson i), ("name", toJson name.toString),
      ("deps", toJson (constants.map (·.name.toString)))]
    ProofGraph.mark s i (mkConst name (c.levelParams.map Level.param)) "named"

def logSearchEvent (event : Json) : MetaM Unit := do
  if let some path ← IO.getEnv "HAMMERPP_EVENTS" then
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn event.compress
    h.flush

private def termType? (expression : Expr) : MetaM (Option Expr) := do
  if expression.hasMVar || expression.hasLooseBVars then return none
  try
    let type ← whnf (← inferType expression)
    if type.isSort || type.isForall || (← isProp type) then return none
    return some type
  catch _ => return none

private partial def enter (term : Expr) (required := false) : SearchM Unit := do
  let s ← get
  if s.slots.contains term || (!required && s.terms.size >= s.limits.terms) then return
  let some _ ← termType? term | return
  let slot := s.terms.size
  modify fun state => { state with
    terms := state.terms.push term
    slots := state.slots.insert term slot
    links := state.links.push ⟨slot, none, 1⟩ }
  for argument in term.getAppArgs do enter argument

private partial def Domain.root (s : Domain) (index : Nat) : Nat :=
  let parent := s.links[index]!.parent
  if parent == index then index else s.root parent

private partial def Domain.path (s : Domain) (index : Nat) : MetaM Expr := do
  let link := s.links[index]!
  let some proof := link.proof | return ← mkEqRefl s.terms[index]!
  mkEqTrans proof (← s.path link.parent)

private def Domain.relation (s : Domain) (lhs rhs : Expr) : MetaM (Option Expr) := do
  if lhs == rhs then return some (← mkEqRefl lhs)
  let some l := s.slots[lhs]? | return none
  let some r := s.slots[rhs]? | return none
  if s.root l != s.root r then return none
  return some (← mkEqTrans (← s.path l) (← mkEqSymm (← s.path r)))

private def merge (left right proof : Expr) : SearchM Unit := do
  enter left
  enter right
  let s ← get
  let some l := s.slots[left]? | return
  let some r := s.slots[right]? | return
  let lroot := s.root l
  let rroot := s.root r
  if lroot == rroot then return
  let join ← mkEqTrans (← mkEqSymm (← s.path l)) (← mkEqTrans proof (← s.path r))
  let lsize := s.links[lroot]!.weight
  let rsize := s.links[rroot]!.weight
  let (small, large, edge) ← if lsize ≤ rsize then pure (lroot, rroot, join)
    else pure (rroot, lroot, ← mkEqSymm join)
  let links := (s.links.set! small ⟨large, some edge, 0⟩).set! large ⟨large, none, lsize + rsize⟩
  set { s with links, merges := s.merges + 1 }

private def Domain.neighbors (s : Domain) (term : Expr) (limit : Nat) : Array Expr := Id.run do
  let some slot := s.slots[term]? | return #[term]
  let root := s.root slot
  let mut found := #[term]
  for i in [:s.terms.size] do
    if found.size >= limit then break
    if i != slot && s.root i == root then found := found.push s.terms[i]!
  return found

/-- An index key identifies applications with equal argument classes. Proofs are built separately. -/
private def Domain.applicationKey (s : Domain) (term : Expr) : Expr × Array Expr :=
  (term.getAppFn, term.getAppArgs.map fun arg =>
    if let some slot := s.slots[arg]? then s.terms[s.root slot]! else arg)

private def Domain.congruence (s : Domain) (lhs rhs : Expr) : MetaM (Option Expr) := do
  let f := lhs.getAppFn
  if f != rhs.getAppFn then return none
  let mut proof ← mkEqRefl f
  let lhs := lhs.getAppArgs
  let rhs := rhs.getAppArgs
  if lhs.size != rhs.size then return none
  for i in [:lhs.size] do
    if lhs[i]! == rhs[i]! then proof ← mkCongrFun proof lhs[i]!
    else
      let some argument ← s.relation lhs[i]! rhs[i]! | return none
      proof ← mkCongr proof argument
  return some proof

private def congruencePass : SearchM Unit := do
  let mut applications : Std.HashMap (Expr × Array Expr) Expr := {}
  for term in (← get).terms do
    unless term.isApp do continue
    let s ← get
    let key := s.applicationKey term
    if let some first := applications[key]? then
      if (s.root s.slots[first]!) != (s.root s.slots[term]!) then
        try
          let some proof ← s.congruence first term | continue
          merge first term proof
        catch _ => pure ()
    else applications := applications.insert key term

private def growContexts : SearchM Unit := do
  for term in (← get).terms do
    let s ← get
    if s.terms.size >= s.limits.terms || !(← withinBudget) then return
    unless term.isApp do continue
    let args := term.getAppArgs
    for i in [:args.size] do
      for equivalent in (s.neighbors args[i]! 4).extract 1 4 do
        let next := mkAppN term.getAppFn (args.set! i equivalent)
        if (← get).slots.contains next then continue
        try
          let some proof ← s.congruence term next | continue
          merge term next proof
        catch _ => pure ()

structure EquationRule where
  name : Name
  proof : Expr
  deriving Inhabited

private inductive Head where
  | constant (name : Name)
  | localSymbol (id : FVarId)
  deriving BEq, Hashable

private def head? (term : Expr) : Option Head :=
  match term.getAppFn with
  | .const name _ => some (.constant name)
  | .fvar id => some (.localSymbol id)
  | _ => none

private def equationType (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ result => pure (result.isAppOfArity ``Eq 3)

/-- Use definitions and scoped hypotheses as equality rules, including equations exposed by definitions. -/
def rulesFor (target : Expr) (helpers : Array Name) : MetaM (Array EquationRule × Array Name) := do
  let mut rules := #[]
  let mut pending := target.getUsedConstants
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      if ← equationType decl.type then
        rules := rules.push ⟨decl.userName, decl.toExpr⟩
        for name in decl.type.getUsedConstants do
          unless pending.contains name do pending := pending.push name
  for name in helpers do
    let proof ← mkConstWithFreshMVarLevels name
    if ← equationType (← inferType proof) then
      rules := rules.push ⟨name, proof⟩
  let mut definitions := #[]
  for i in [:96] do
    let some name := pending[i]? | break
    let some (.defnInfo _) := (← getEnv).find? name | continue
    let some equations ← getEqnsFor? name | continue
    for eqn in equations do
      if definitions.contains eqn then continue
      let proof ← mkConstWithFreshMVarLevels eqn
      let type ← inferType proof
      if ← equationType type then
        definitions := definitions.push eqn
        rules := rules.push ⟨eqn, proof⟩
        for dependency in type.getUsedConstants do
          unless pending.contains dependency do pending := pending.push dependency
        if definitions.size >= 64 then return (rules, definitions)
  return (rules, definitions)

private partial def finishArguments (s : Domain) (args : Array Expr) (pos fuel : Nat) : MetaM Bool := do
  if pos >= args.size then return true
  let arg ← instantiateMVars args[pos]!
  unless arg.isMVar do return ← finishArguments s args (pos + 1) fuel
  let type ← instantiateMVars (← inferType arg)
  if ← isProp type then
    let mut candidates := #[]
    if type.isAppOfArity ``Eq 3 then
      if let some proof ← s.relation type.getAppArgs[1]! type.getAppArgs[2]! then
        candidates := candidates.push proof
      if ← withNewMCtxDepth (isDefEq type.getAppArgs[1]! type.getAppArgs[2]!) then
        candidates := candidates.push (← mkEqRefl type.getAppArgs[1]!)
    for decl in ← getLCtx do
      if !decl.isImplementationDetail && (← isProp decl.type) then candidates := candidates.push decl.toExpr
    for proof in candidates do
      let saved ← Meta.saveState
      if ← withReducible (isDefEq type (← inferType proof)) then
        if ← isDefEq arg proof then
          if ← finishArguments s args (pos + 1) fuel then return true
      saved.restore
    return false
  if fuel == 0 then return false
  let mut eligible := 0
  for term in s.terms do
    let saved ← Meta.saveState
    if ← isDefEq type (← inferType term) then
      eligible := eligible + 1
      if ← isDefEq arg term then
        if ← finishArguments s args (pos + 1) (fuel - 1) then return true
    saved.restore
    if eligible >= 6 then break
  return false

private partial def matchModulo (s : Domain) (pattern term : Expr) (budget : Nat) : MetaM Bool := do
  if budget == 0 then return false
  for form in s.neighbors term 5 do
    let saved ← Meta.saveState
    -- The definition equations are explicit search rules. Keep matching from
    -- recursively evaluating those definitions while comparing two patterns.
    if ← withReducible (isDefEq pattern form) then return true
    saved.restore
    let leftArgs := pattern.getAppArgs
    let rightArgs := form.getAppArgs
    if !leftArgs.isEmpty && leftArgs.size == rightArgs.size && head? pattern == head? form then
      let mut matched := true
      for i in [:leftArgs.size] do
        unless ← matchModulo s leftArgs[i]! rightArgs[i]! (budget - 1) do
          matched := false
          break
      if matched then return true
      saved.restore
  return false

private def instantiateRule (s : Domain) (rule : EquationRule) (term : Option Expr)
    (reverse : Bool) : MetaM (Option (Expr × Expr × Expr)) := withoutModifyingState do
  let (args, _, type) ← forallMetaTelescopeReducing (← inferType rule.proof)
  unless type.isAppOfArity ``Eq 3 do return none
  let pattern := type.getAppArgs[if reverse then 2 else 1]!
  if let some term := term then
    if !pattern.isApp || head? pattern != head? term then return none
    unless ← matchModulo s pattern term 8 do return none
  else if !args.isEmpty then return none
  unless ← finishArguments s args 0 2 do return none
  let value ← instantiateMVars (mkAppN rule.proof args)
  if value.hasMVar then return none
  let type ← instantiateMVars (← inferType value)
  let lhs := type.getAppArgs[1]!
  let rhs := type.getAppArgs[2]!
  if lhs.hasMVar || rhs.hasMVar then return none
  return some (lhs, rhs, value)

private def seedConstructors (terms : Array Expr) : SearchM Unit := do
  let mut visited : Std.HashSet Expr := {}
  for term in terms do
    let some type ← termType? term | continue
    if visited.contains type then continue
    visited := visited.insert type
    let .const name levels := type.getAppFn | continue
    let some (.inductInfo info) := (← getEnv).find? name | continue
    let params := type.getAppArgs.extract 0 info.numParams
    for ctor in info.ctors do
      let node := mkAppN (mkConst ctor levels) params
      let fits : MetaM Bool := withoutModifyingState do isDefEq (← inferType node) type
      if ← fits then enter node

private abbrev RuleIndex := Std.HashMap Head (Array (EquationRule × Bool))

private def indexRules (rules : Array EquationRule) (reverse : Bool) : MetaM RuleIndex := do
  let mut index : RuleIndex := {}
  for rule in rules do
    let positions ← forallTelescopeReducing (← inferType rule.proof) fun binders body => do
      let mut positions := #[]
      for side in (if reverse then #[false, true] else #[false]) do
        let pattern := body.getAppArgs[if side then 2 else 1]!
        if pattern.isApp && !binders.contains pattern.getAppFn then
          if let some head := head? pattern then positions := positions.push (head, side)
      return positions
    for (head, side) in positions do index := index.insert head ((index.getD head #[]).push (rule, side))
  return index

/-- Give a quantified induction hypothesis concrete arguments before rewriting.
    Prefer live constructor contexts and variables, then other reachable terms. -/
private def requestIH (rules : Array EquationRule) : SearchM Unit := do
  for r in rules do
    unless r.proof.isFVar do continue
    let ty ← inferType r.proof
    unless ty.isForall do continue
    let s ← get
    let locals := s.terms.filter (·.isFVar)
    let constructed := s.terms.filter fun e => e.isApp && e.getAppFn.isConst
    let choices := (locals ++ constructed ++ s.terms).foldl (fun acc v =>
      if acc.contains v then acc else acc.push v) (#[] : Array Expr)
    let mut partials := #[r.proof]
    for _ in [:5] do
      let mut next := #[]
      for fn in partials do
        unless ← withinBudget do return
        let t ← whnf (← inferType fn)
        if let .forallE _ dom _ _ := t then
          for a in choices do
            if next.size >= 18 then break
            if ← withReducible (isDefEq dom (← inferType a)) then
              let app := mkApp fn a
              unless next.contains app do next := next.push app
        else if t.isAppOfArity ``Eq 3 then
          let args := t.getAppArgs
          merge args[1]! args[2]! fn
          modify fun d => {d with requests := d.requests+1}
      if next.isEmpty then break
      partials := next

private def applyRules (index : RuleIndex) : SearchM Unit := do
  for term in (← get).terms do
    let some head := head? term | continue
    for (rule, reverse) in index.getD head #[] do
      if !(← withinBudget) then return
      modify fun state => { state with matchCount := state.matchCount + 1 }
      let result ← try instantiateRule (← get) rule (some term) reverse catch _ => pure none
      if let some (lhs, rhs, proof) := result then
        let before := (← get).merges
        merge lhs rhs proof
        if (← get).merges > before && !(← get).used.contains rule.name then
          modify fun d => {d with used := d.used.push rule.name}

private def close (left right : Expr) (rules : Array EquationRule) (extra : Array Expr) :
    SearchM (Option Expr) := do
  enter left true
  enter right true
  for term in extra do enter term
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do enter decl.toExpr
  seedConstructors (← get).terms
  for rule in rules do
    let result ← try instantiateRule (← get) rule none false catch _ => pure none
    if let some (lhs, rhs, proof) := result then
        let before := (← get).merges
        merge lhs rhs proof
        if (← get).merges > before && !(← get).used.contains rule.name then
          modify fun d => {d with used := d.used.push rule.name}
  -- Drive congruence to a fixed point on requested ground contexts before
  -- speculative reverse matching can consume the remainder of the domain.
  if !(← get).limits.induction then
    for _ in [:(← get).limits.terms] do
      let n := (← get).merges
      congruencePass
      if (← get).merges == n || !(← withinBudget) then break
    if let some proof ← (← get).relation left right then return some proof
  let prioritized := if (← get).limits.induction then
      rules.filter (fun r => r.proof.isFVar || !(r.name.toString.contains "lhHelper")) ++
      rules.filter (fun r => !r.proof.isFVar && r.name.toString.contains "lhHelper")
    else rules
  let index ← indexRules prioritized (← get).limits.reverse
  for round in [:(← get).limits.rounds] do
    if let some proof ← (← get).relation left right then return some proof
    if !(← withinBudget) then break
    let previous ← get
    applyRules index
    if round == 0 && (← get).limits.induction then requestIH rules
    congruencePass
    growContexts
    let current ← get
    if current.merges == previous.merges && current.terms.size == previous.terms.size then break
  return ← (← get).relation left right

private partial def constructorBlockers (binders : Array Expr) (pattern term : Expr) :
    MetaM (Option (Array FVarId)) := do
  if binders.contains pattern then return some #[]
  if let .fvar id := term then
    let head := (← whnf (← inferType term)).getAppFn.constName?
    let env ← getEnv
    if head.any (fun name => (env.find? name).any fun info =>
      match info with | .inductInfo _ => true | _ => false) then
      return some #[id]
    return none
  unless head? pattern == head? term do return none
  let xs := pattern.getAppArgs
  let ys := term.getAppArgs
  if xs.size != ys.size then return none
  let mut result := #[]
  for i in [:xs.size] do
    let some blockers ← constructorBlockers binders xs[i]! ys[i]! | return none
    result := result ++ blockers
  return some result

private def countBlockers (equations : Array Name) (terms : Array Expr) :
    MetaM (Std.HashMap FVarId Nat) := do
  let mut votes : Std.HashMap FVarId Nat := {}
  for name in equations do
    let patterns ← forallTelescopeReducing (← getConstInfo name).type fun binders body => do
      let pattern := body.getAppArgs[1]!
      let mut found := #[]
      for term in terms do
        if head? pattern == head? term then
          if let some blocked ← constructorBlockers binders pattern term then
            found := found ++ blocked
      return found
    for id in patterns do votes := votes.insert id (votes.getD id 0 + 1)
  return votes

private def residualPairs (domain : Domain) (left right : Expr) : MetaM (Array (Expr × Expr)) := do
  let env ← getEnv
  let mut pending := #[(left, right)]
  let mut output := #[]
  for i in [:12] do
    let some (left, right) := pending[i]? | break
    for lhs in domain.neighbors left 5 do
      for rhs in domain.neighbors right 5 do
        if (← domain.relation lhs rhs).isSome then continue
        let head := lhs.getAppFn.constName?
        if head == rhs.getAppFn.constName? && head.any (fun name => (env.find? name).any fun info =>
            match info with | .ctorInfo _ => true | _ => false) then
          for pair in lhs.getAppArgs.zip rhs.getAppArgs do
            if pair.1 != pair.2 && !pending.contains pair && pending.size < 12 then
              pending := pending.push pair
        else unless output.contains (lhs, rhs) do output := output.push (lhs, rhs)
  return output

/-- Search is untrusted. Each recorded edge contains a Lean theorem application or an equality proof. -/
def equalitySearch (goal : MVarId) (limits : EqualityLimits) (deadline : Nat)
    (helpers : Array Name := #[]) (extra : Array Expr := #[])
    (scopedRules : Array EquationRule := #[]) : MetaM EqualityResult :=
  goal.withContext do
    let target ← whnf (← goal.getType)
    unless target.isAppOfArity ``Eq 3 do throwError "AlgITP equality search expects an equality"
    let left := target.getAppArgs[1]!
    let right := target.getAppArgs[2]!
    let (rules, definitions) ← rulesFor target helpers
    let initial : Domain := { limits, deadline, untilWork := (← IO.getNumHeartbeats) + limits.work * 1000 }
    let (proof, domain) ← (close left right (rules ++ scopedRules) extra).run initial
    let residuals ← if proof.isNone then residualPairs domain left right else pure #[]
    let blockers ← if proof.isNone then countBlockers definitions domain.terms else pure {}
    let mut bridges := #[]
    if proof.isNone then
      -- Cache endpoint paths once, before the Cartesian product.
      let mut rightPaths := #[]
      for b in domain.neighbors right limits.neighbors do
        if let some path ← domain.relation right b then rightPaths := rightPaths.push (b, path)
      for a in domain.neighbors left limits.neighbors do
        let some path ← domain.relation left a | continue
        for (b, path') in rightPaths do bridges := bridges.push ⟨a, b, path, path'⟩
    return ⟨proof, residuals, bridges, domain.terms, definitions, blockers, domain.matchCount, domain.merges,
      ← stopReason domain, domain.requests, domain.used⟩

end LeanHammerPlusPlus.AlgITP
