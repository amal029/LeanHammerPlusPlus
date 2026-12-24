import LeanHammerPlusPlus.AlgITP.Flow
import LeanHammerPlusPlus.Transfer
import LeanHammerPlusPlus.Unified
import LeanHammerPlusPlus.AlgITP.Equality
import LeanHammerPlusPlus.AlgITP.Oracle
import LeanHammerPlusPlus.InductiveCore
import LeanHammerPlusPlus.AlgITP.Hypothetical
import LeanHammerPlusPlus.AlgITP.Dynamic
import Lean.Util.CollectLevelParams

open Lean Meta Elab Tactic

namespace LeanHammerPlusPlus.AlgITP

private structure Event where
  phase : String
  status : String
  gap : String := ""
  detail : String := ""
  deriving ToJson

local instance : Inhabited InductiveCore.Proposal := ⟨⟨default,"",0⟩⟩

private structure Link where
  source : Nat
  parent : Nat
  hit : Hypothetical.Hit

private structure Request where
  item : Nat
  cause : Nat
  kind : String
  priority : Nat
  certificate : Option (Expr × Name) := none

private structure Feedback where
  -- IDs start at 1 in the append-only proposal array. 0 denotes the theorem.
  links : Array Link := #[]
  pending : Array Request := #[]
  failed : Array Nat := #[]
  retries : Std.HashMap Nat Nat := {}
  spent : Nat := 0
  probes : Nat := 0

private structure Search where
  deadline : Nat
  events : IO.Ref (Array Event)
  counts : IO.Ref (Std.TreeMap String Nat)
  bank : IO.Ref (Array Name)
  proposals : IO.Ref (Array InductiveCore.Proposal)
  proposed : IO.Ref (Std.HashSet Expr)
  accepted : IO.Ref (Std.HashSet Expr)
  tested : IO.Ref (Std.HashSet Expr)
  tried : IO.Ref (Std.HashMap Expr (Nat × Nat))
  signature : IO.Ref (Array Name)
  directed : IO.Ref (Array Name)
  guide : Oracle.Guide
  labels : IO.Ref Oracle.Labels
  hyp : Bool
  feedback : IO.Ref Feedback
  dynamic : IO.Ref (Option Dynamic.Index)
  flow : IO.Ref Flow.Model
  algebraViews : IO.Ref Tower.Profile

private def rankedBank (s : Search) (names : Array Name) : MetaM (Array Name) := do
  if s.guide.level == 0 then return names
  return Oracle.prioritize names (← s.labels.get)

private def note (s : Search) (phase status : String) (gap := "") (detail := "") : TacticM Unit := do
  s.counts.modify fun counts =>
    let key := phase ++ "." ++ status
    counts.insert key (counts.getD key 0 + 1)
  s.events.modify fun events =>
    events.push ⟨phase, status, gap, detail⟩
  logSearchEvent (toJson (Event.mk phase status gap detail))

private def withinTime (s : Search) : TacticM Bool := do
  checkSystem "AlgITP"
  return (← IO.monoMsNow) < s.deadline

private def bounded (heartbeats : Nat) (task : TacticM α) : TacticM α := do
  let start ← IO.getNumHeartbeats
  withTheReader Core.Context
    (fun ctx => { ctx with initHeartbeats := start, maxHeartbeats := heartbeats * 1000 }) task

private def attempt (action : TacticM Bool) : TacticM Bool := do
  let snapshot ← Tactic.saveState
  let result ← tryCatchRuntimeEx action (fun _ => pure false)
  unless result do snapshot.restore
  return result

-- In a closed equational telescope the types of the abstracted data variables
-- are determined by their argument positions. Relabel by first use in the term.
private partial def canonicalTerm (e : Expr) : StateM (Array Nat) Expr := do
  match e with
  | .bvar i =>
    let vars ← get
    if let some j := vars.idxOf? i then return mkBVar j
    set (vars.push i)
    return mkBVar vars.size
  | .app f x => return mkApp (← canonicalTerm f) (← canonicalTerm x)
  | .mdata _ a => canonicalTerm a
  | _ => return e

private partial def equationKey (e : Expr) : Expr :=
  match e with
  | .forallE _ _ t _ => equationKey t
  | _ =>
    if e.isAppOfArity ``Eq 3 then
      let args := e.getAppArgs
      let l := (canonicalTerm e).run' #[]
      let r := (canonicalTerm (mkApp3 e.getAppFn args[0]! args[2]! args[1]!)).run' #[]
      if Expr.lt l r then l else r
    else e

private def queue (s : Search) (proposals : Array InductiveCore.Proposal) : TacticM Unit := do
  for proposal in proposals do
    let key := equationKey proposal.type
    unless (← s.proposed.get).contains key do
      s.proposed.modify (·.insert key)
      s.proposals.modify (·.push proposal)
      ProofGraph.proposal proposal.type proposal.origin (← s.proposals.get).size
      note s "conjecture" "queued" (← ppExpr proposal.type).pretty proposal.origin

private def semanticRetry (s : Search) : TacticM Unit := do
  unless ← Semantic.enabled do return
  let (names,laws) ← Memory.pending (← s.bank.get)
  for n in names do
    let ty := (← getConstInfo n).type
    if ty.getForallBody.isAppOfArity ``Eq 3 then
      s.bank.modify (·.push n)
      s.directed.modify (·.push n)
  queue s laws

private def transferViews (s : Search) (views : Tower.Profile) : TacticM Unit := do
  let (rules,gaps) ← Memory.algebra views
  for n in rules do
    s.bank.modify (·.push n)
    s.directed.modify (·.push n)
  queue s gaps

private def promote (s : Search) (type value : Expr) : TacticM Unit := do
  let value ← instantiateMVars value
  unless !value.hasMVar && !value.hasFVar && !value.hasSorry do
    throwError "AlgITP lemma proof has unresolved dependencies"
  let name ← if value.constName?.any (fun n => n.toString.contains ".lhHelperHammer_") then do
    unless ← isDefEq (← inferType value) type do throwError "unexpected proposition for nested lemma"
    pure value.constName!
  else do
    let n ← mkAuxDeclName `lhHelper
    let levels := ((Lean.collectLevelParams {} type).collect value).params.toList
    addDecl (.thmDecl { name := n, levelParams := levels, type, value })
    archiveHelper n
    pure n
  let deps := value.getUsedConstants.filter (← s.bank.get).contains
  note s "dependencies" "checked" name.toString (toString deps)
  s.bank.modify (·.push name)
  s.accepted.modify (·.insert type)
  note s "conjecture" "proved" (← ppExpr type).pretty name.toString
  if let some hit := s.guide.identify type then
    s.labels.modify (·.push (name, hit))
    Oracle.record "select" (if hit.root then "direct" else "support") s!"{hit.label} {name}" hit.shape

private structure Plan where
  wave : Nat
  helper : Bool
  rootVariables : Std.HashSet Name
  visits : IO.Ref Nat

private def Plan.nodeLimit (p : Plan) : Nat :=
  if p.helper then #[12, 24, 36, 46][p.wave]! else #[25, 54, 85, 100][p.wave]!

private def Plan.limits (p : Plan) : EqualityLimits :=
  { terms := if p.helper then #[36, 46, 64, 90][p.wave]! else #[52, 64, 74, 112][p.wave]!
    matchLimit := #[2500, 4200, 6400, 8600][p.wave]!
    reverse := p.wave >= 2, induction := true }

private def Plan.depth (p : Plan) : Nat := #[2, 3, 4, 4][p.wave]!

private def choices (goal : MVarId) (plan : Plan) (result : EqualityResult) (depth : Nat) :
    MetaM (Array (LocalDecl × Bool)) := do
  let ranked ← InductiveCore.inductionChoices goal
  let available := ranked.filter fun (decl, _) =>
    plan.rootVariables.contains decl.userName.eraseMacroScopes || result.blockers.contains decl.fvarId
  let ranked := available.qsort fun (a, _) (b, _) =>
    result.blockers.getD a.fvarId 0 > result.blockers.getD b.fvarId 0
  if depth == 0 then return ranked
  let cases := (ranked.filter fun (decl, _) => result.blockers.contains decl.fvarId ||
    (depth == 1 && plan.rootVariables.contains decl.userName.eraseMacroScopes)).map
    fun (decl, _) => (decl, false)
  if depth != 1 || plan.wave == 0 then return cases
  let inner := ranked.filter fun (decl, recursor) =>
    recursor && plan.rootVariables.contains decl.userName.eraseMacroScopes
  return if plan.wave >= 2 then inner ++ cases else cases ++ inner

-- Restoring failed attempts is essential. A partial simp must not discard an
-- induction hypothesis, bind a metavariable in another branch or change the goal.
private def localLibrary (s : Search) (g : MVarId) (site : String) (depth : Nat) : TacticM Bool := do
  let some idx ← s.dynamic.get | return false
  if !(← withinTime s) then return false
  let done ← attempt do
    tryCatchRuntimeEx (bounded 7000 do
      let extra := (← s.signature.get) ++ (← s.directed.get)
      if ← Dynamic.close idx g site depth extra then
        setGoals []
        return true
      return false) (fun e => do
        note s "dynamic.limit" site "" ((← e.toMessageData.toString).take 160).toString
        return false)
  return done

/-- Discharge a branch by the defining equations, proved helpers and its local IHs.
    Keep the original goal intact if the directed rewrites do not close it. -/
private def simplifyBranch (s : Search) (goal : MVarId) (site := "rewrite") (depth := 0) : TacticM Bool := attempt do
  bounded 4500 do
    let mut rules : SimpTheorems := {}
    for eq in (← s.signature.get) ++ (← s.directed.get) do
      try rules ← rules.addConst eq catch _ => pure ()
    for d in ← localDeclarations do
      if ← isProp d.type then
        try rules ← rules.add (.fvar d.fvarId) #[] d.toExpr catch _ => pure ()
    let ctx ← Simp.mkContext {maxSteps := 260} #[rules] (← getSimpCongrTheorems)
    let (next, _) ← simpTarget goal ctx
    if let some child := next then
      if (← s.dynamic.get).isSome && (← child.getType) != (← goal.getType) then
        if ← localLibrary s child (site ++ ".normalized") depth then return true
      child.refl
    note s "rewrite" "closed"
    return true

/-- Use the actual goal arguments to specialize proved associativity and
    commutativity laws. Typeclass evidence is local to this branch. -/
private def installAC (g : MVarId) (bank : Array Name) : MetaM MVarId := do
  let mut child := g
  for name in bank do
    let value ← mkConstWithFreshMVarLevels name
    let arity ← forallTelescope (← inferType value) fun xs body => do
      if !body.isAppOfArity ``Eq 3 then return 0
      let a := body.getAppArgs[1]!
      let b := body.getAppArgs[2]!
      if a.getAppFn != b.getAppFn || a.getAppNumArgs < 2 || b.getAppNumArgs < 2 then return 0
      let left := a.appFn!.appArg!
      let right := a.appArg!
      if left == b.appArg! && right == b.appFn!.appArg! && xs.size >= 2 then return 2
      if left.getAppFn == a.getAppFn && b.appArg!.getAppFn == b.getAppFn && xs.size >= 3 then return 3
      return 0
    if arity == 0 then continue
    child ← child.withContext do
      let t ← inferType value
      let count ← forallTelescope t fun xs _ => pure xs.size
      let mut inputs := #[value]
      for _ in [:count-arity] do
        let mut next := #[]
        for v in inputs do
          let .forallE _ dom _ _ ← inferType v | continue
          for d in ← localDeclarations do
            if ← withoutModifyingState (isDefEq dom d.type) then
              next := next.push (mkApp v d.toExpr)
        inputs := next.extract 0 3
      for proof in inputs do
        try
          let cls := if arity == 3 then ``Std.Associative.mk else ``Std.Commutative.mk
          let inst ← mkAppM cls #[proof]
          let inst ← instantiateMVars inst
          if inst.hasMVar then continue
          check inst
          let ty ← inferType inst
          let ext := mkForall (← mkFreshUserName `checkedOp) .instImplicit ty (← child.getType)
          let aux ← mkFreshExprSyntheticOpaqueMVar ext
          let (_,newGoal) ← aux.mvarId!.intro1P
          child.assign (mkApp aux inst)
          return newGoal
        catch _ => pure ()
      return child
  return child

/-- Reduce the actual two endpoints before generating the next term domain.
    This preserves the equality proof even when simplification does not finish. -/
private def normalizedGoal (s : Search) (goal : MVarId) (useAll : Bool) :
    TacticM (Option MVarId) := goal.withContext do
  let mut rules : SimpTheorems := {}
  for eq in (← s.signature.get) do
    try rules ← rules.addConst eq catch _ => pure ()
  for d in ← localDeclarations do
    if ← isProp d.type then
      try rules ← rules.add (.fvar d.fvarId) #[] d.toExpr catch _ => pure ()
  let bank ← s.bank.get
  let names ← if useAll then pure bank else s.directed.get
  for eq in ← rankedBank s names.reverse do
    try rules ← rules.addConst eq catch _ => pure ()
  let ctx ← Simp.mkContext { maxSteps := 360 } #[rules] (← getSimpCongrTheorems)
  let (next, _) ← simpTarget goal ctx
  return next

private def useBank (s : Search) (goal : MVarId) (deep : Bool) : TacticM Bool := attempt do
  let bank ← s.bank.get
  if bank.isEmpty then return false
  bounded 6400 do
    let some child ← normalizedGoal s goal true | do
      note s "application" "normalized"
      setGoals []
      return true
    let directed ← s.directed.get
    if ← attempt (do
        let ac ← installAC child directed
        setGoals [ac]
        evalTactic (← `(tactic| (ac_rfl; done)))
        pure true) then
      note s "application" "ac"
      return true
    if !deep then return false
    if ← attempt (do
        let ranked ← rankedBank s bank.reverse
        if s.guide.level > 0 then
          Oracle.record "bank" "rewrite" (toString (ranked.extract 0 12))
        InductiveCore.rewriteClosure child (ranked.extract 0 12) 14
        pure true) then
      note s "application" "joined"
      setGoals []
      return true
    return false

/-- A hint names an actual checked theorem and live data arguments. Try the
    historical orientation, backtracking to the default tactics on failure. -/
private def applyFirst (s : Search) (goal : MVarId) (edges : Array EquationRule) : TacticM Bool := do
  if edges.isEmpty then return false
  attempt do
    let mut g := goal
    for edge in edges do
      let t ← g.getType
      if ← isDefEq (← inferType edge.proof) t then
        g.assign edge.proof
        Oracle.record "apply" "exact" edge.name.toString
        setGoals []
        return true
      let snap ← Tactic.saveState
      try
        let step ← g.rewrite t edge.proof false
        if !step.mvarIds.isEmpty || step.eNew == t || step.eNew.hasMVar then
          snap.restore
          continue
        g ← g.replaceTargetEq step.eNew step.eqProof
        Oracle.record "apply" "rewrite" edge.name.toString (← ppExpr step.eNew).pretty
        if ← attempt (do g.refl; return true) then
          setGoals []
          Oracle.record "apply" "closed" edge.name.toString
          return true
      catch _ => snap.restore
    if g != goal && (← simplifyBranch s g) then
      Oracle.record "apply" "simplified" s!"{edges.size} available"
      return true
    return false

/-- Fast structural recursion first. Generalize non-major variables for the
    induction hypothesis, then split the *other* root arguments before trying
    fresh recursive fields. Failed branches also feed the conjecture queue. -/
private partial def structural (s : Search) (g : MVarId) (depth : Nat)
    (roots : Array Name) (fuel : IO.Ref Nat) (untilMs : Nat) (harvest helper : Bool) :
    TacticM Bool := do
  if (← IO.monoMsNow) >= untilMs || (← fuel.get) == 0 then return false
  if ← ProofGraph.useReady g "structural" then
    setGoals []
    return true
  fuel.modify (· - 1)
  let (_, goal) ← g.intros
  ProofGraph.refinement g [goal] "intro"
  goal.withContext do
    setGoals [goal]
    if s.guide.level >= 2 then
      let edges ← Oracle.instances s.guide (← goal.getType) (← s.labels.get)
      if ← applyFirst s goal edges then return true
    let site := if helper then "helper.structural" else "target.structural"
    if ← localLibrary s goal site depth then return true
    if ← simplifyBranch s goal site depth then return true
    if ← useBank s goal false then return true
    let live ← Flow.rank (← s.flow.get) goal (← InductiveCore.inductionChoices goal)
    let names := if depth == 0 then live.map (·.1.userName.eraseMacroScopes) else roots
    if harvest && depth > 0 && (← s.proposals.get).size < 390 then
      let _ ← attempt do
        let some child ← normalizedGoal s goal false | return false
        let ps ← bounded 2400 (InductiveCore.liftedResiduals child)
        queue s ps
        let ty ← child.getType
        if ty.isAppOfArity ``Eq 3 then
          queue s (← InductiveCore.frontierProposals child #[(ty.getAppArgs[1]!,ty.getAppArgs[2]!)])
        return false
    if depth >= 3 then return false
    let choices := live.toList.mergeSort fun a b =>
      names.contains a.1.userName.eraseMacroScopes || !(names.contains b.1.userName.eraseMacroScopes)
    let opts := choices.toArray.map fun (d,r) => (d,r && depth == 0)
    let opts ← Oracle.splits s.guide goal opts live
    for (major,induction) in opts.extract 0 (if depth == 0 then 4 else 3) do
      if (← IO.monoMsNow) >= untilMs || (← fuel.get) == 0 then return false
      let ok ← attempt do
        let children ← if induction then do
          try InductiveCore.split goal major true true
          catch _ => InductiveCore.split goal major true false
        else InductiveCore.split goal major false false
        ProofGraph.refinement goal children (if induction then "induction" else "cases")
        for child in children do
          unless ← structural s child (depth+1) names fuel untilMs harvest helper do
            ProofGraph.blocked child (depth+1)
            return false
          ProofGraph.solved child (if induction then "induction" else "cases")
        setGoals []
        return true
      if ok then
        note s "structural" (if induction then "induction" else "cases") "" major.userName.toString
        return true
    return false

/-- Is an actual multi-branch induction waiting on just one child? Ignore
    singleton implications, including links to speculative cuts. -/
private def lastInductionCase : MetaM Bool := do
  let some graph := ProofGraph.ext.getState (← getEnv) | return false
  if graph.stage != 9 || (← graph.control.get).busy then return false
  let st ← graph.state.get
  let some root := st.nodes[0]? | return false
  if root.proof.isSome then return false
  for key in root.alternatives do
    let edge := st.plans[key]!
    if edge.via == "induction" && edge.children.size > 1 &&
       (edge.children.filter fun i => st.nodes[i]!.proof.isNone).size == 1 then
      return true
  return false

private def tryStructure (s : Search) (goal : MVarId) (target : Bool) (harvest := false) : TacticM Bool := do
  let retry := target && !harvest && (← lastInductionCase)
  let deadline := min s.deadline ((← IO.monoMsNow) + if retry then 4400 else if target then 1350 else 440)
  let fuel ← IO.mkRef (if target then 54 else 25)
  let done ← attempt (structural s goal 0 #[] fuel deadline harvest (!target))
  note s (if target then "target.structural" else "helper.structural") (if done then "closed" else "open")
  return done

private partial def visit (s : Search) (p : Plan) (depth : Nat) (goal : MVarId) : TacticM Bool := do
  if ← goal.isAssigned then return true
  if !(← withinTime s) || (← p.visits.get) >= p.nodeLimit then return false
  if ← ProofGraph.useReady goal "visit" then
    setGoals []
    return true
  p.visits.modify (· + 1)
  let entry := goal
  let (_, goal) ← goal.intros
  ProofGraph.refinement entry [goal] "intro"
  goal.withContext do
    setGoals [goal]
    let edges ← if s.guide.level >= 2 then
        Oracle.instances s.guide (← goal.getType) (← s.labels.get)
      else pure #[]
    if ← applyFirst s goal edges then return true
    let site := if p.helper then "helper.plan" else "target.plan"
    if ← localLibrary s goal site depth then return true
    if (depth > 0 || !(← s.bank.get).isEmpty || (← s.dynamic.get).isSome) &&
        (← simplifyBranch s goal site depth) then return true
    if !p.helper && (← useBank s goal (depth > 0)) then return true
    let bank ← s.bank.get
    let outcome ← tryCatchRuntimeEx
      (some <$> equalitySearch goal p.limits s.deadline (← rankedBank s bank.reverse) #[] edges)
      (fun error => do
        note s "equality" "interrupted" "" (← error.toMessageData.toString)
        pure none)
    let some result := outcome | return false
    note s "domain" result.stop "" s!"{result.requests} IH requests, specialized {result.specializations}"
    if result.proof.isNone && p.wave >= 2 && result.requests > 0 then
      let focus := (result.residuals.extract 0 6).flatMap fun (l,r) => #[l,r] ++ l.getAppArgs ++ r.getAppArgs
      if !focus.isEmpty && (← withinTime s) then
        let retry ← equalitySearch goal {p.limits with reverse := true} s.deadline (← rankedBank s (← s.bank.get)) focus edges
        note s "refocus" (if retry.proof.isSome then "closed" else "open") "" s!"{focus.size} terms, {retry.requests} IH requests"
        if let some proof := retry.proof then
          goal.assign proof
          setGoals []
          return true
    if let some proof := result.proof then
      goal.assign proof
      setGoals []
      note s "equality" "closed"
      return true
    note s "equality" "open" ""
      s!"{result.terms.size} terms, {result.matchCount} matches, {result.merges} equality merges"
    if depth <= 2 && (← s.proposals.get).size < 420 + p.wave*120 then
      let residuals ← tryCatchRuntimeEx
        (bounded 6000 (InductiveCore.frontierProposals goal result.residuals)) (fun e => do
          note s "abstraction" "interrupted" "" (← e.toMessageData.toString)
          return #[])
      queue s residuals
    -- Do not replace the induction decision at the root. A blocked child
    -- retains its induction hypotheses when the handler abstracts it.
    if depth > 0 then
      if ← dispatchObligation "subgoal"
          (if p.helper then "datatype.helper_branch" else "datatype.target_branch")
          depth goal (← s.signature.get) s.deadline then
        note s "nested" "closed" "" s!"depth {depth}"
        return true
    if depth >= p.depth then return false
    let opts ← choices goal p result depth
    let opts ← if s.guide.level == 3 then
        Oracle.splits s.guide goal opts (← InductiveCore.inductionChoices goal)
      else pure opts
    for (major, induction) in opts do
      let family := if induction then "induction" else "cases"
      let solved ← attempt do
        note s family "selected" "" major.userName.eraseMacroScopes.toString
        let goals ← if induction then do
          try InductiveCore.split goal major true true
          catch _ => InductiveCore.split goal major true false
        else InductiveCore.split goal major false false
        ProofGraph.refinement goal goals family
        for child in goals do
          unless ← visit s p (depth + 1) child do
            ProofGraph.blocked child (depth+1)
            return false
          ProofGraph.solved child family
        setGoals []
        return true
      note s family (if solved then "closed" else "open")
      if solved then return true
    return false

private def tryPlan (s : Search) (goal : MVarId) (wave : Nat) (helper : Bool) : TacticM Bool :=
  attempt do
    if ← goal.isAssigned then return true
    if ← ProofGraph.useReady goal "plan" then
      setGoals []
      return true
    let (_, body) ← goal.intros
    ProofGraph.refinement goal [body] "intro"
    body.withContext do
      let roots := (← localDeclarations).map (·.userName.eraseMacroScopes)
      let plan : Plan := ⟨wave, helper, Std.HashSet.ofList roots.toList, ← IO.mkRef 0⟩
      let solved ← visit s plan 0 body
      note s (if helper then "helper.search" else "target.search") (if solved then "closed" else "open")
      return solved

private def seed (s : Search) (goal : MVarId) : TacticM Unit := goal.withContext do
  -- Resolve all definition names in the same state as proposal generation.
  -- Materialize them before any exploratory induction can roll the state back.
  let (_, definitions) ← rulesFor (← goal.getType) #[]
  s.signature.set definitions
  let proposals ← forallTelescopeReducing (← goal.getType) fun _ target => do
    let schema ← abstractGap target
    s.proposed.modify (·.insert (equationKey schema.type))
    let body ← mkFreshExprSyntheticOpaqueMVar target
    InductiveCore.theoryProposals body.mvarId! definitions
  note s "signature" "generated" "" s!"{definitions.size} equations, {proposals.size} proposals"
  try
    let m ← Flow.analyze (← goal.getType) definitions
    s.flow.set m
    queue s ((← Flow.jobs m).map (·.p))
  catch e => note s "flow" "unavailable" "" (← e.toMessageData.toString)
  queue s proposals

private partial def cost : Expr → Nat
  | .app f a => 1 + cost f + cost a
  | .forallE _ _ t _ => cost t
  | _ => 1

private def order (p : InductiveCore.Proposal) : Nat × Nat :=
  let priority := match p.origin with
    | "left unit schema" | "right unit schema" => 0
    | "associativity schema" | "commutativity schema" => 1
    | "involution schema" => 6
    | "accumulator strengthening" | "accumulator decomposition" => 5
    | "observer composition" | "reversed observer composition" => 4
    | _ => p.priority
  (priority, cost p.type)

/-- Fair admission. Each cycle has reserved slots for generalized gaps,
    signatures and unmodified residuals. An unresolved candidate cannot keep
    the whole next batch occupied just because another lemma was proved. -/
private def interleave (pending : Array InductiveCore.Proposal) (goal : MVarId)
    (wave : Nat) (s : Search) : TacticM (Array InductiveCore.Proposal) := do
  let relevant := (← goal.getType).getUsedConstants
  let mut groups : Array (Array (Nat × InductiveCore.Proposal)) := #[#[],#[],#[]]
  let previous ← s.tried.get
  for p in pending do
    let general := p.origin.endsWith "abstraction"
    let idx := if general then 0 else if p.priority < 7 then 1 else 2
    let overlap := (p.type.getUsedConstants.filter fun n => n != ``Eq && relevant.contains n).size
    let fresh := if (previous[p.type]?).any (·.1 == wave) then 3000 else 0
    let structural := if idx == 1 then 30 * (order p).1 else if p.priority <= 6 then 0 else 20
    let mut body := p.type
    let mut binders := 0
    while body.isForall do
      body := body.bindingBody!
      binders := binders + 1
    let mut penalty := 0
    for n in body.getUsedConstants do
      if let some (.ctorInfo _) := (← getEnv).find? n then penalty := penalty + 9
    let score := fresh + structural + 2 * cost p.type + penalty + (35 - min 35 (4*binders+5*overlap))
    groups := groups.modify idx (·.push (score,p))
  let lanes := groups.map fun xs =>
    (xs.toList.mergeSort (fun a b => a.1 <= b.1)).toArray.map Prod.snd
  note s "ranking" "lanes" "" s!"abstract {lanes[0]!.size}, structural {lanes[1]!.size}, residual {lanes[2]!.size}"
  let mut order := #[]
  let mut cursor := #[0,0,0]
  for _ in [:pending.size] do
    for i in #[1,0,2,0,1,2] do
      if let some p := lanes[i]![cursor[i]!]? then
        order := order.push p
        cursor := cursor.modify i (·+1)
    if order.size == pending.size then break
  return order

private def itemId (s : Search) (type : Expr) : TacticM Nat := do
  return 1 + (← s.proposals.get).findIdx (·.type == type)

private def event (s : Search) (kind status : String) (source parent : Nat)
    (fields : List (String × Json) := []) : TacticM Unit := do
  let record := Json.mkObj ([("source", toJson source), ("parent", toJson parent),
    ("bank", toJson (← s.bank.get).size), ("ms", toJson (← IO.monoMsNow))] ++ fields)
  note s ("hyp." ++ kind) status "" record.compress

private def offerRequest (s : Search) (r : Request) : TacticM Unit := do
  let state ← s.feedback.get
  if state.pending.any (fun a => a.item == r.item && a.priority <= r.priority) then return
  s.feedback.set {state with pending := (state.pending.filter (·.item != r.item)).push r}
  event s "schedule" r.kind r.item r.cause

/-- Test P on the theorem or a previously failed generalized helper Q. All
    hypotheses live exclusively in the scratch metavariable context. -/
private def inspectPair (s : Search) (goal : MVarId) (source parent : Nat)
    (rules : SimpTheorems) (stop : Nat) (live : Bool) : TacticM (Option Link) := do
  let ps ← s.proposals.get
  let some p := ps[source-1]? | return none
  let target ← if parent == 0 then goal.getType else pure ps[parent-1]!.type
  if source == parent || equationKey p.type == equationKey target then return none
  let now ← IO.monoMsNow
  if now >= stop || (← s.feedback.get).probes >= 900 then return none
  let snap ← Tactic.saveState
  let (hit, reason) ← tryCatchRuntimeEx (do
    let answer ← bounded 3500 do
      if parent == 0 then
        goal.withContext <| Hypothetical.probe p.type target rules stop
      else
        withLCtx {} #[] <| Hypothetical.probe p.type target rules stop
    return (answer, ""))
    (fun ex => do return (({} : Hypothetical.Hit), ((← ex.toMessageData.toString).take 160).toString))
  snap.restore
  s.feedback.modify fun st => {st with probes := st.probes + 1}
  let doneAt ← IO.monoMsNow
  let status := if !reason.isEmpty then "limited" else if hit.implication.isSome then "full"
    else if hit.used > 0 then "branch" else if doneAt >= stop then "cutoff" else "miss"
  event s "probe" status source parent [
    ("trigger", toJson (if live then "proved" else "pending")), ("via", toJson hit.via),
    ("uses", toJson hit.used), ("branches", toJson hit.branches),
    ("elapsed", toJson ((← IO.monoMsNow)-now)), ("reason", toJson reason)]
  if hit.used == 0 then return none
  ProofGraph.observe "probe" fun s => do
    if let some proof := hit.implication then
      let child ← s.intern p.type "prerequisite"
      if parent == 0 then
        goal.withContext do
          let ref ← s.generalize goal "target"
          let recipe ← withLocalDeclD .anonymous p.type fun h => do
            let body ← mkLambdaFVars ref.schema.arguments (mkApp proof h)
            mkLambdaFVars #[h] body
          s.connect ref.id #[child] recipe "hyp.target"
      else
        let id ← s.intern target "dependent"
        s.connect id #[child] proof "hyp.helper"
    else
      s.log "hint" [("source",toJson source),("parent",toJson parent),("used",toJson hit.used)]
  return some ⟨source,parent,hit⟩

private def pendingStop (s : Search) (start limit : Nat) : TacticM Nat := do
  let info ← s.feedback.get
  if info.probes >= 900 then return start
  return min (s.deadline - 250) (start + min limit (8500 - info.spent))

private def charge (s : Search) (start : Nat) : TacticM Unit := do
  let dt := (← IO.monoMsNow) - start
  s.feedback.modify fun st => {st with spent := st.spent + dt}

/-- Search for a useful prerequisite among still unproved proposals. Prefer
    complete conditional proofs, then branch closures. Keep ordinary slots. -/
private def seek (s : Search) (goal : MVarId) (parent : Nat)
    (candidates : Array InductiveCore.Proposal) : TacticM Unit := do
  let start ← IO.monoMsNow
  let isRoot := parent == 0
  let stop ← pendingStop s start (if isRoot then 580 else 195)
  if start >= stop then return
  let bank ← s.bank.get
  let rules ← Hypothetical.rulesFor ((← s.signature.get) ++ bank)
  let tried ← s.tried.get
  let accepted ← s.accepted.get
  let ps ← s.proposals.get
  let mut tested := 0
  let mut branches := 0
  let mut full := 0
  let front := candidates.extract 0 (if isRoot then 30 else 10)
  let pool := front ++ (candidates.filter (·.priority <= 6)) ++ candidates
  let mut seen : Std.HashSet Expr := {}
  for p in pool do
    if (← IO.monoMsNow) >= stop || full >= 2 ||
        tested >= (if isRoot then 64 else 24) then break
    if seen.contains p.type || accepted.contains p.type ||
        (tried[p.type]?).any (·.2 == bank.size) then continue
    seen := seen.insert p.type
    let id := 1 + ps.findIdx (·.type == p.type)
    if id == parent || id > ps.size then continue
    let links := (← s.feedback.get).links
    if links.any (fun l => l.source == id && l.parent == parent && l.hit.implication.isSome) then continue
    tested := tested + 1
    let some edge ← inspectPair s goal id parent rules stop false | continue
    let complete := edge.hit.implication.isSome
    if !complete && branches >= 2 then continue
    if complete then full := full + 1 else branches := branches + 1
    s.feedback.modify fun st => {st with links :=
      (st.links.filter (fun l => l.source != id || l.parent != parent)).push edge}
    let priority := if complete then (if isRoot then 1 else 2) else (if isRoot then 4 else 5)
    offerRequest s ⟨id,parent,if complete then "support" else "branch",priority,none⟩
  charge s start

/-- When a new proof arrives, wake dependents. A second bounded pass tests
    older failed obligations with the *previous* bank plus just the new fact. -/
private def awaken (s : Search) (goal : MVarId) (id : Nat) (name : Name) : TacticM Bool := do
  let st ← s.feedback.get
  let ps ← s.proposals.get
  let bank ← s.bank.get
  let accepted ← s.accepted.get
  let mut edges := st.links.filter (·.source == id)
  let start ← IO.monoMsNow
  let stop ← pendingStop s start 120
  if start < stop && !st.failed.isEmpty then
    let prior := bank.pop
    let rules ← Hypothetical.rulesFor ((← s.signature.get) ++ prior)
    let mut count := 0
    for parent in st.failed.reverse do
      if count >= 10 || (← IO.monoMsNow) >= stop then break
      if id == parent || accepted.contains ps[parent-1]!.type ||
          edges.any (fun e => e.parent == parent && e.hit.implication.isSome) then continue
      count := count + 1
      let some edge ← inspectPair s goal id parent rules stop true | continue
      edges := (edges.filter (·.parent != parent)).push edge
    charge s start
  s.feedback.modify fun f => {f with
    failed := f.failed.filter (· != id)
    links := f.links.filter (fun l => l.source != id && l.parent != id)}
  for edge in edges do
    let parent := edge.parent
    if parent == 0 then
      let some proof := edge.hit.implication | continue
      let ok ← attempt do
        let term ← goal.withContext <| Hypothetical.discharge proof name (← goal.getType)
        goal.assign term
        setGoals []
        return true
      event s "target" (if ok then "discharged" else "rejected") id 0
      if ok then return true
    else if !accepted.contains ps[parent-1]!.type then
      let cert := edge.hit.implication.map fun f => (f,name)
      if cert.isNone && st.retries.getD parent 0 >= 2 then
        event s "wake" "capped" id parent
        continue
      event s "wake" (if cert.isSome then "full" else "branch") id parent
      offerRequest s ⟨parent,id,if cert.isSome then "discharge" else "retry",
        if cert.isSome then 0 else 3,cert⟩
  return false

private def selectRequest (s : Search) (wave : Nat) : TacticM (Option Request) := do
  let state ← s.feedback.get
  let accepted ← s.accepted.get
  let ps ← s.proposals.get
  let tried ← s.tried.get
  let size := (← s.bank.get).size
  let pending := state.pending.filter fun r =>
    let t := ps[r.item-1]!.type
    !accepted.contains t && (r.certificate.isSome || tried[t]? != some (wave,size))
  let some head := pending[0]? | do
    s.feedback.set {state with pending := #[]}
    return none
  let ordering ← ProofGraph.Global.priorities
  let rank : Request → Nat := fun r =>
    if r.certificate.isSome then 0
    else match ordering.findIdx? (· == ps[r.item-1]!.type) with
      | some i => i+1
      | none => ordering.size+r.priority+2
  let selected := pending.foldl (fun a b => if rank b < rank a then b else a) head
  let retries := if selected.kind == "retry" then
    state.retries.insert selected.item (state.retries.getD selected.item 0 + 1) else state.retries
  s.feedback.set {state with pending := pending.filter (·.item != selected.item), retries}
  return some selected

/-- A nested search can finish a conjecture after the parent has tried it.
    Re-check each such closed proof in the parent's current environment
    before permitting simplification or an AC instance. -/
private def retryReady (s : Search) (goal : MVarId) : TacticM Bool := do
  unless ← lastInductionCase do return false
  let some graph := ProofGraph.ext.getState (← getEnv) | return false
  let st ← graph.state.get
  let mut added := 0
  for p in ← s.proposals.get do
    if added >= 4 || !(← withinTime s) then break
    if p.priority > 6 || (← s.accepted.get).contains p.type then continue
    let some i := st.ids[p.type]? | continue
    if st.nodes[i]!.source.isNone then continue
    if ← attempt (do
      let hole ← mkFreshExprMVarAt {} {} p.type .syntheticOpaque
      unless ← ProofGraph.useReady hole.mvarId! "parent.retry" do return false
      let proof ← instantiateMVars hole
      checkWithKernel proof
      promote s p.type proof
      let name := (← s.bank.get).back!
      s.directed.modify (·.push name)
      return true) then
      added := added+1
      note s "parent.retry" "checked" (← ppExpr p.type).pretty s!"node {i}"
  if added == 0 then return false
  let closed ← tryStructure s goal true
  note s "parent.retry" (if closed then "closed" else "open") "" s!"laws {added}"
  return closed

private def search (s : Search) (goal : MVarId) : TacticM Bool := do
  let cache? ← if (← IO.getEnv "HAMMERPP_DYNAMIC") == some "1" then do
      pure (some (← IO.mkRef (#[] : Array Store.Offer)))
    else pure none
  let useScope := (Store.scopeOf (← goal.getType)).isSome
  let imported ← if useScope then Store.retrieve goal equationKey (min s.deadline ((← IO.monoMsNow)+8500)) cache? else pure #[]
  if let some graph := ProofGraph.ext.getState (← getEnv) then
    let env ← getEnv
    let c ← graph.control.get
    for n in c.discovered.reverse.extract 0 32 do
      if env.contains n && !imported.contains n then
        let t := (← getConstInfo n).type
        if (← forallTelescope t fun _ b => pure (b.isAppOfArity ``Eq 3)) then
          s.bank.modify (·.push n)
          s.proposed.modify (·.insert (equationKey t))
  if let some ref := cache? then
    let offers ← ref.get
    unless offers.isEmpty do
      s.dynamic.set (some (← Dynamic.prepare offers imported equationKey s.deadline))
  for n in imported do
    let t := (← getConstInfo n).type
    s.bank.modify (·.push n)
    s.proposed.modify (·.insert (equationKey t))
  seed s goal
  semanticRetry s
  -- Keep the same checked snapshot. Pass its relevant evidence into the
  -- dataflow plugins and route unresolved candidates to the existing lanes.
  let flow ← s.flow.get
  if !flow.ops.isEmpty then
    let done ← tryCatchRuntimeEx (goal.withContext do
      let visible := flow.ops.map (·.term.getAppFn.constName!)
      let initial ← (← s.bank.get).filterM fun n => do
        let t := (← getConstInfo n).type
        return t.getUsedConstants.any visible.contains
      let extra ← Flow.drive flow goal (initial.extract 0 16)
      s.algebraViews.set extra.algebra
      transferViews s extra.algebra
      for n in extra.bank do
        if !(← s.bank.get).contains n then
          s.bank.modify (·.push n)
          s.directed.modify (·.push n)
          let t := (← getConstInfo n).type
          s.accepted.modify (·.insert t)
      return extra.closed) (fun e => do
        note s "flow" "exception" "" (← e.toMessageData.toString)
        return false)
    if done then
      setGoals []
      return true
  if ← tryStructure s goal true true then return true
  if ← tryPlan s goal 0 false then return true
  -- Give blocked nested constructor cases a deeper pass before unrelated
  -- conjectures consume the budget for an initial induction.
  if ((← s.counts.get).getD "cases.open" 0) >= 4 then
    if ← tryPlan s goal 1 false then return true
  for wave in [:4] do
    if !(← withinTime s) then return false
    if wave > 0 then
      if ← tryPlan s goal wave false then return true
    for _ in [:(if wave == 2 then 3 else 2 : Nat)] do
      let oldSize := (← s.bank.get).size
      semanticRetry s
      let accepted ← s.accepted.get
      let pending := (← s.proposals.get).filter fun p => !accepted.contains p.type
      let ranked ← interleave pending goal wave s
      if s.hyp then seek s goal 0 ranked
      if ← ProofGraph.Global.pulse goal "wave" ((← s.signature.get) ++ (← s.bank.get)) then
        setGoals []
        return true
      if s.hyp then
        for t in (← ProofGraph.Global.priorities).extract 0 4 do
          let ps ← s.proposals.get
          if let some i := ps.findIdx? (·.type == t) then
            if !(← s.accepted.get).contains t then
              offerRequest s ⟨i+1,0,"global",1,none⟩
      let mut count := 0
      let mut cursor := 0
      let mut extra := 0
      let mut promoted : Std.HashSet Expr := {}
      for _ in [:ranked.size + (if s.hyp then 12 else 0)] do
        if !(← withinTime s) then return false
        if ← ProofGraph.useReady goal "before-pick" then
          setGoals []
          return true
        if ← retryReady s goal then return true
        let request ← if s.hyp && extra < 12 then selectRequest s wave else pure none
        if request.isNone && cursor >= ranked.size then break
        let proposal ← if let some pick := request then do
            pure (← s.proposals.get)[pick.item-1]!
          else pure ranked[cursor]!
        if request.isSome then
          extra := extra + 1
          promoted := promoted.insert proposal.type
        else
          cursor := cursor + 1
          if s.hyp && promoted.contains proposal.type then continue
        let bank := (← s.bank.get).size
        if (← s.tried.get)[proposal.type]? == some (wave, bank) &&
            (request.bind (·.certificate)).isNone then continue
        unless (← s.tested.get).contains proposal.type do
          s.tested.modify (·.insert proposal.type)
          if ← tryCatchRuntimeEx (bounded 1800 (InductiveCore.sampledConflict proposal.type)) (fun _ => pure false) then
            s.accepted.modify (·.insert proposal.type)
            note s "conjecture" "counterexample" (← ppExpr proposal.type).pretty proposal.origin
            if let some r := request then event s "reject" "counterexample" r.item r.cause
            continue
        if count >= #[38, 32, 24, 20][wave]! then break
        count := count + 1
        let id ← if s.hyp then itemId s proposal.type else pure 0
        let prior := (← s.tried.get).contains proposal.type
        if s.hyp then
          let f ← s.feedback.get
          event s "pick" ((request.map (·.kind)).getD "ordinary") id ((request.map (·.cause)).getD 0)
            [("wave",toJson wave),("slot",toJson count),("previous",toJson prior),
            ("probeMs",toJson f.spent),("probes",toJson f.probes),
            ("rank",toJson ((ranked.findIdx? (·.type == proposal.type)).map (·+1)))]
        s.tried.modify (·.insert proposal.type (wave,bank))
        let proved ← attempt do
          note s "conjecture" "attempt" (← ppExpr proposal.type).pretty proposal.origin
          let hole ← mkFreshExprMVarAt {} {} proposal.type .syntheticOpaque
          let certified ← if ← ProofGraph.useReady hole.mvarId! "helper" then pure true
            else if let some (proof,name) := request.bind (·.certificate) then do
              let ok ← attempt do
                let term ← Hypothetical.discharge proof name proposal.type
                if term.hasFVar then return false
                hole.mvarId!.assign term
                return true
              event s "helper" (if ok then "discharged" else "rejected") id ((request.map (·.cause)).getD 0)
              pure ok
            else pure false
          unless certified do
            let quick ← tryStructure s hole.mvarId! false
            unless quick do
              let admitted := proposal.priority <= 6 || proposal.origin.endsWith "abstraction" ||
                count % 3 == 0 || wave > 0 || request.isSome
              if !admitted then return false
              unless ← tryPlan s hole.mvarId! wave true do
                unless ← dispatchObligation "lemma" ("datatype." ++ proposal.origin) 1
                  hole.mvarId! (← s.signature.get) s.deadline do return false
          promote s proposal.type hole
          try
            let n := (← s.bank.get).back!
            let before ← s.algebraViews.get
            let after ← goal.withContext (Flow.register before n)
            s.algebraViews.set after
            if after.size > before.size then
              goal.withContext (transferViews s after)
              let fresh := after.extract before.size after.size
              for j in ← goal.withContext (Flow.jobs (← s.flow.get)) do
                if j.depends.any (fun op => fresh.any fun v => v.args.contains op) then
                  let k := (← s.proposals.get).findIdx fun p => equationKey p.type == equationKey j.p.type
                  if k < (← s.proposals.get).size && k+1 != id && !(← s.accepted.get).contains j.p.type then
                    offerRequest s ⟨k+1,id,"checked law",0,none⟩
                    note s "flow" "wake" n.toString j.p.origin
          catch _ => pure ()
          if proposal.priority <= 6 then do
            let name := (← s.bank.get).back!
            s.directed.modify (·.push name)
          return true
        if count % 6 == 0 then
          if ← ProofGraph.Global.pulse goal "helper" ((← s.signature.get) ++ (← s.bank.get)) then
            setGoals []
            return true
        if ← ProofGraph.useReady goal "after-helper" then
          setGoals []
          return true
        if s.hyp then
          event s "result" (if proved then "proved" else "open") id ((request.map (·.cause)).getD 0)
          if proved then
            if ← awaken s goal id (← s.bank.get).back! then return true
          else
            s.feedback.modify fun f => {f with failed := (f.failed.filter (· != id)).push id}
            if !prior || request.isSome then
              let ps ← s.proposals.get
              seek s goal id (ranked ++ ps.extract (ps.size - 16) ps.size)
        if proved then
          note s "specialization" "retry" (← ppExpr proposal.type).pretty s!"bank {bank+1}"
          if ← goal.withContext (useBank s goal true) then return true
          if ← tryStructure s goal true then return true
          if proposal.origin.endsWith "abstraction" || (bank+1) % 6 == 0 then
            if ← tryPlan s goal wave false then return true
      if ← ProofGraph.useReady goal "wave" then
        setGoals []
        return true
      if (← s.bank.get).size == oldSize then break
      if ← tryPlan s goal wave false then return true
    if wave == 0 && (← s.bank.get).isEmpty then
      if ← tryPlan s goal 1 false then return true
  return false

/-- The archived datatype search schedule, with Lean theorem applications as equality witnesses. -/
def runDatatype : TacticM Unit := do
  let now ← IO.monoMsNow
  let guide ← Oracle.load
  if guide.level > 0 then Oracle.record "config" "ready" s!"{guide.level} {guide.heads.size} {guide.actions.size} {guide.plans.size}"
  let s : Search := ⟨← ProofGraph.Global.deadline (now+116000), ← IO.mkRef #[], ← IO.mkRef {}, ← IO.mkRef #[],
    ← IO.mkRef #[], ← IO.mkRef {}, ← IO.mkRef {}, ← IO.mkRef {}, ← IO.mkRef {}, ← IO.mkRef #[], ← IO.mkRef #[], guide, ← IO.mkRef #[],
    (← IO.getEnv "HAMMERPP_HYPOTHETICAL") == some "1", ← IO.mkRef {}, ← IO.mkRef none, ← IO.mkRef {}, ← IO.mkRef #[]⟩
  note s "strategy" (if s.hyp then "hypothetical" else "baseline")
  let goals ← getGoals
  let solved ← tryCatchRuntimeEx (do
    for g in goals do
      unless ← search s g do
        ProofGraph.blocked g 0
        return false
    return true) (fun e => do
      note s "search" "exception" "" (← e.toMessageData.toString)
      return false)
  if s.hyp then
    let f ← s.feedback.get
    event s "summary" (if solved then "closed" else "open") 0 0
      [("probes",toJson f.probes), ("probeMs",toJson f.spent),
       ("requests",toJson f.pending.size), ("links",toJson f.links.size), ("failed",toJson f.failed.size)]
  let metric := Json.mkObj ((← s.counts.get).toList.map fun (key, value) => (key, toJson value))
  logInfo m!"HAMMERPP_METRICS {metric.compress}"
  logInfo m!"HAMMERPP_TRACE {(toJson (← s.events.get)).compress}"
  unless solved do throwError "hammer++ datatype search exhausted"
  pruneSolvedGoals

elab "lean_algitp_datatype" : tactic => runDatatype

end LeanHammerPlusPlus.AlgITP
