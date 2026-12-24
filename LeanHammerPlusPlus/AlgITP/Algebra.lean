import LeanHammerPlusPlus.Unified
import LeanHammerPlusPlus.AlgITP.Equality
import LeanHammerPlusPlus.AlgITP.Library
import LeanHammerPlusPlus.AlgITP.CollectionSeed
import LeanHammerPlusPlus.AlgITP.AlgebraLemmas
import LeanHammerPlusPlus.InductiveCore
import Lean.Meta.AbstractMVars
import Lean.Util.CollectLevelParams

open Lean Meta Elab Tactic

namespace LeanHammerPlusPlus.AlgITP

private inductive Shape where
  | associative
  | commutative
  | expansion
  | decreasing
  | other
  deriving BEq

private structure Law where
  name : Name
  proof : Expr
  shape : Shape
  rigid : Bool
  learned : Bool

private structure ScopedLemma where
  name : Name
  arguments : Array Expr

private partial def weight (term : Expr) : Nat :=
  if term.isApp then term.getAppArgs.foldl (fun n x => n + weight x) 1 else 1

private def classify (lhs rhs : Expr) : Shape := Id.run do
  let lf := lhs.getAppFn
  let rf := rhs.getAppFn
  if let #[a, b] := lhs.getAppArgs then
    if let #[c, d] := rhs.getAppArgs then
      if lf == rf then
        if a == d && b == c then return .commutative
        if a.getAppFn == lf && d.getAppFn == lf then
          if let #[x, y] := a.getAppArgs then
            if d.getAppArgs == #[y, b] && x == c then return .associative
      if lf != rf && c.isApp && d.isApp && c.getAppFn == lf && d.getAppFn == lf then
        return .expansion
  if weight lhs > weight rhs then return .decreasing
  return .other

private def law? (name : Name) (proof : Expr) (learned : Bool) : MetaM (Option Law) := do
  forallTelescopeReducing (← inferType proof) fun params body => do
    let #[_, lhs, rhs] := body.getAppArgs | return none
    unless body.isAppOf ``Eq do return none
    return some ⟨name, proof, classify lhs rhs, !learned && params.isEmpty, learned⟩

private def scopedRules (bank : Array ScopedLemma) : MetaM (Array EquationRule) := do
  let env ← getEnv
  let context ← getLCtx
  let mut rules := #[]
  for lemma in bank do
    if env.contains lemma.name && lemma.arguments.all (fun arg => (context.find? arg.fvarId!).isSome) then
      let proof := mkAppN (← mkConstWithFreshMVarLevels lemma.name) lemma.arguments
      rules := rules.push ⟨lemma.name, proof⟩
  return rules

private def inputLaws (bank : Array ScopedLemma) : MetaM (Array Law) := do
  let mut laws := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && (← isProp decl.type) then
      if let some law ← law? decl.userName decl.toExpr false then laws := laws.push law
  for rule in ← scopedRules bank do
    if let some law ← law? rule.name rule.proof true then laws := laws.push law
  return laws

private def withACInstances (goal : MVarId) (laws : Array Law) : MetaM MVarId := do
  let mut current := goal
  for law in laws do
    if !(law.shape == .associative || law.shape == .commutative) then continue
    current ← current.withContext do
      let ctor := if law.shape == .associative then ``Std.Associative.mk else ``Std.Commutative.mk
      let inst ← try mkAppM ctor #[law.proof] catch _ => return current
      if inst.hasMVar then return current
      let expected ← inferType inst
      let conclusion ← current.getType
      let newType := mkForall (← mkFreshUserName `operationLaw) .instImplicit expected conclusion
      let child ← mkFreshExprSyntheticOpaqueMVar newType (← current.getTag)
      current.assign (mkApp child inst)
      return (← child.mvarId!.intro1P).2
  return current

private def attempt (action : TacticM Bool) : TacticM Bool := do
  let saved ← Tactic.saveState
  let success ← tryCatchRuntimeEx action (fun _ => pure false)
  unless success do saved.restore
  return success

private def bounded (heartbeats : Nat) (action : TacticM α) : TacticM α := do
  let start ← IO.getNumHeartbeats
  withTheReader Core.Context
    (fun c => { c with initHeartbeats := start, maxHeartbeats := heartbeats * 1000 }) action

private def normalizePass (goal : MVarId) (laws : Array Law) (reverseAssoc expand reverseGiven : Bool) :
    TacticM Unit := goal.withContext do
  let mut rules : SimpTheorems := {}
  for law in laws do
    let includeLaw := law.rigid || law.learned || law.shape == .associative || law.shape == .commutative ||
      law.shape == .decreasing || (expand && law.shape == .expansion)
    unless includeLaw do continue
    let reverseRule := (reverseAssoc && law.shape == .associative) || (reverseGiven && law.rigid)
    if let .fvar id := law.proof then
      rules ← rules.add (.fvar id) #[] law.proof reverseRule
    else rules ← rules.add (.other law.name) #[] law.proof reverseRule
  let ctx ← Simp.mkContext { maxSteps := 700 } #[rules] (← getSimpCongrTheorems)
  let (next, _) ← simpTarget goal ctx
  if let some child := next then
    setGoals [child]
    evalTactic (← `(tactic| (ac_rfl; done)))
  else setGoals []

/-- Try the checked reductions before allowing expansive or permutative laws.
    The second pass can now specialize a rule on an exposed subexpression. -/
private def normalizeWithReuse (g : MVarId) (laws : Array Law) : TacticM Unit := g.withContext do
  let mut reductions : SimpTheorems := {}
  for law in laws.reverse do
    if !law.rigid && law.shape != .decreasing then continue
    try
      if law.proof.isFVar then
        reductions ← reductions.add (.fvar law.proof.fvarId!) #[] law.proof
      else reductions ← reductions.add (.other law.name) #[] law.proof
    catch _ => pure ()
  let ctx ← Simp.mkContext { maxSteps := 650 } #[reductions] (← getSimpCongrTheorems)
  let (next,_) ← simpTarget g ctx
  let some next := next | do setGoals []; return
  let focused := laws.filter fun law =>
    law.rigid || law.shape == .associative || law.shape == .commutative ||
      law.shape == .decreasing || law.shape == .expansion
  normalizePass next focused false true false

private def normalize (goal : MVarId) (bank : Array ScopedLemma) : TacticM Bool := attempt do
  goal.withContext do
    let laws ← inputLaws bank
    let current ← withACInstances goal laws
    if ← attempt (do setGoals [current]; evalTactic (← `(tactic| (ac_rfl; done))); pure true) then return true
    if !bank.isEmpty then
      if ← attempt (bounded 7400 (normalizeWithReuse current laws *> pure true)) then return true
    for reverseAssoc in [false, true] do
      for expand in [false, true] do
        if ← attempt (bounded 9000 (normalizePass current laws reverseAssoc expand false *> pure true)) then return true
    if laws.any (·.rigid) then
      if ← attempt (bounded 9000 (normalizePass current laws true false true *> pure true)) then return true
    return false

private structure AlgebraSearch where
  endTime : Nat
  bank : IO.Ref (Array ScopedLemma)
  checked : IO.Ref (Std.HashSet Expr)
  terms : IO.Ref (Array Expr)
  metrics : IO.Ref (Std.TreeMap String Nat)
  log : IO.Ref (Array Json)
  attempted : IO.Ref (Std.HashSet Expr)
  rootAfterRetrieval : IO.Ref (Option MVarId)

private def record (s : AlgebraSearch) (phase status : String) (detail := "") : TacticM Unit := do
  s.metrics.modify fun counts =>
    let key := phase ++ "." ++ status
    counts.insert key (counts.getD key 0 + 1)
  let event := Json.mkObj [("phase", toJson phase), ("status", toJson status), ("detail", toJson detail)]
  s.log.modify (·.push event)
  logSearchEvent event

private def available (limit : Nat) : TacticM Bool := do
  checkSystem "AlgITP algebra"
  return (← IO.monoMsNow) < limit

private def publish (s : AlgebraSearch) (type proof : Expr)
    (specialize : Option (Array Expr) := none) : TacticM Expr := do
  let proof ← instantiateMVars proof
  unless !proof.hasFVar && !proof.hasMVar && !proof.hasSorry do
    throwError "AlgITP algebra lemma was not closed"
  -- A generalized bridge proved directly by Hammer was already checked and published.
  if let some n := proof.constName? then
    if n.toString.contains ".lhHelperHammer_" && (← isDefEq (← inferType proof) type) then
      return proof
  let name ← mkAuxDeclName `lhHelper
  let levels := ((Lean.collectLevelParams {} type).collect proof).params.toList
  addDecl (.thmDecl { name, levelParams := levels, type, value := proof })
  archiveHelper name
  record s "publish" "checked" s!"{name} {(← ppExpr type).pretty} uses {proof.getUsedConstants.filter (fun n => n.toString.contains "lhHelper")}"
  if let some arguments := specialize then
    let context ← getLCtx
    let available := arguments.takeWhile (fun arg => (context.find? arg.fvarId!).isSome)
    s.checked.modify (·.insert type)
    s.bank.modify (·.push ⟨name, available⟩)
  return mkConst name (levels.map Level.param)

private def overlapProof (g : MVarId) (outer inner : Law) (outRev inRev : Bool) :
    MetaM (Option CheckedAlgebraLemma) := g.withContext do
  withoutModifyingState do
    try
      let (args, _, type) ← forallMetaTelescopeReducing (← inferType outer.proof)
      let #[_, lhs, rhs] := type.getAppArgs | return none
      let (pivot, endpoint) := if outRev then (rhs, lhs) else (lhs, rhs)
      unless pivot.isApp do return none
      let step ← g.rewrite pivot inner.proof inRev
      let rewritten ← instantiateMVars step.eNew
      if ← withNewMCtxDepth (isDefEq rewritten endpoint) then return none
      if weight rewritten + weight endpoint > 46 then return none
      let outerProof := mkAppN outer.proof args
      let forward ← if outRev then mkEqSymm outerProof else pure outerProof
      let proof ← mkEqTrans (← mkEqSymm step.eqProof) forward
      let localProof := (← abstractMVars proof).expr
      let localType ← inferType localProof
      let locals := (← localDeclarations).filter fun d => localProof.containsFVar d.fvarId
      let schema ← abstractGap localType (locals.map (·.toExpr))
      let closed ← mkLambdaFVars schema.arguments localProof
      if closed.hasFVar || closed.hasMVar then return none
      return some ⟨schema.type, closed, schema.arguments, s!"{outer.name} and {inner.name}"⟩
    catch _ => return none

private def overlaps (s : AlgebraSearch) (g : MVarId) (chained : Bool) (limit : Nat) : TacticM Nat :=
  g.withContext do
    let limit := min limit ((← IO.monoMsNow) + if chained then 7200 else 3600)
    let bank ← s.bank.get
    let laws ← inputLaws bank
    -- Handle the associative critical pairs with neutral-element reductions
    -- directly. Prefer target-reducing pairs to arbitrary expansions.
    let sources := laws.filter fun law => law.shape != .commutative
    let mut attempts := 0
    let mut accepted := 0
    for outer in sources do
      for inner in sources do
        if outer.name == inner.name || inner.shape == .associative then continue
        if outer.shape == .associative && !inner.rigid && inner.shape != .decreasing then continue
        for (outRev, inRev) in [(false, false), (false, true), (true, false), (true, true)] do
          if attempts >= (if chained then 144 else 72) || accepted >= 8 || !(← available limit) then
            return accepted
          attempts := attempts + 1
          let result ← tryCatchRuntimeEx (bounded 1500 (overlapProof g outer inner outRev inRev))
            (fun _ => pure none)
          let some lemma := result | continue
          if (← s.checked.get).contains lemma.statement then continue
          if (← publish s lemma.statement lemma.proof (some lemma.arguments)).isConst then
            accepted := accepted + 1
            record s "overlap" "checked" lemma.origin
    return accepted

private def completeBridge (goal : MVarId) (paths : EqualityBridge) (proof : Expr) : MetaM Unit :=
  goal.withContext do
    goal.assign (← mkEqTrans paths.fromLeft (← mkEqTrans proof (← mkEqSymm paths.fromRight)))

private partial def difference (a b : Expr) : Nat :=
  if a == b then 0
  else if a.isApp && b.isApp && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
    (a.getAppArgs.zip b.getAppArgs).foldl (fun n (x,y) => n + difference x y) 0
  else weight a + weight b

private partial def collectTerms (t : Expr) (acc : Array Expr) : Array Expr :=
  if acc.size >= 224 || acc.contains t || t.hasLooseBVars then acc
  else t.getAppArgs.foldl (fun xs u => collectTerms u xs) (acc.push t)

private def retainedTerms (s : AlgebraSearch) (g : MVarId) (cap : Nat) (support : Array Expr) :
    MetaM (Array Expr) := do
  let context ← getLCtx
  let target ← g.getType
  let l := target.getAppArgs[1]!
  let r := target.getAppArgs[2]!
  let mut wanted := support
  for d in ← localDeclarations do
    if d.type.isAppOfArity ``Eq 3 then
      for t in d.type.getAppArgs.extract 1 3 do wanted := collectTerms t wanted
  let available := (← s.terms.get).filter fun term =>
    (Lean.collectFVars {} term).fvarSet.toArray.all (fun id => (context.find? id).isSome)
  let score := fun t => 2 * min (difference t l) (difference t r) + weight t
  let ranked := available.qsort fun a b => score a < score b
  return (wanted ++ ranked).extract 0 (cap * 2 / 3)

private def newLaws (s : AlgebraSearch) (g : MVarId) (depth : Nat) : TacticM Bool := do
  let mut changed := false
  let p ← Tower.discover
  let transports ← if (Tower.enabled p `transport).isEmpty then pure #[] else transportPremises g
  let reductions ← tryCatchRuntimeEx (bounded 10000 (reducePremises g))
    (fun e => do record s "reduction" "interrupted" (← e.toMessageData.toString); return #[])
  let cancels ← if (Tower.enabled p `cancel).isEmpty then pure #[] else cancellationOverlaps g
  let structured ← tryCatchRuntimeEx (bounded 18000 (structuredLemmas g p (depth == 0)))
    (fun e => do record s "structured" "interrupted" (← e.toMessageData.toString); return #[])
  ProofGraph.observe "dispatch" fun graph => do
    graph.log "towerJobs" [("depth",toJson depth),
      ("actions",toJson ((transports ++ reductions ++ cancels ++ structured).map (·.origin)))]
  let mut learned := #[]
  for c in transports ++ reductions ++ cancels ++ structured do
    let ctx ← getLCtx
    let args := c.arguments.takeWhile (fun a => (ctx.find? a.fvarId!).isSome)
    let env ← getEnv
    if (← s.bank.get).any (fun entry => entry.arguments == args &&
        ((env.find? entry.name).any (fun info => info.type == c.statement))) then continue
    let decl ← publish s c.statement c.proof (some c.arguments)
    learned := learned.push (mkAppN decl args)
    record s "structured" "checked" c.origin
    changed := true
  if depth == 0 && changed then
    -- A newly published proof may discharge a previously missing requirement.
    -- Never put an unproved graph proposal in this set.
    let grown ← Tower.discover learned
    let extra := grown.filter fun v => !Tower.has p v.kind v.args
    if !extra.isEmpty then
      ProofGraph.observe "towerGrowth" fun graph => do
        graph.log "towerGrowth" [("views",← Tower.describe extra)]
    for c in ← activatedInverses grown do
      let n ← publish s c.statement c.proof (some c.arguments)
      record s "structured" "checked" c.origin
      ProofGraph.observe "activation" fun graph => do
        graph.log "towerApplied" [("helper",toJson n.constName!.toString),("action",toJson c.origin)]
  return changed

private def repairCommutation (s : AlgebraSearch) (g : MVarId) : TacticM Bool := do
  let some c ← commutingGap g | return false
  record s "factor" "generalized" (← ppExpr c.statement).pretty
  let decl ← publish s c.statement c.proof (some c.arguments)
  let some p ← composeCommutation g (mkAppN decl c.arguments) | return false
  g.assign p
  record s "factor" "specialized" decl.constName!.toString
  return true

-- Use the public theory at each child. Do not make previous retrieval results
-- premises of the next generalized theorem.
private def retrieve (s : AlgebraSearch) (g : MVarId) (depth limit : Nat) : TacticM MVarId := do
  if let some graph := ProofGraph.ext.getState (← getEnv) then
    if (← graph.control.get).noImports then
      record s "library" "bypassed" s!"depth {depth}"
      return g
  let profile ← g.withContext do Tower.discover ((← scopedRules (← s.bank.get)).map (·.proof))
  let offers ← tryCatchRuntimeEx (bounded 26000 (retrieveLibrary g profile
    (min limit ((← IO.monoMsNow) + if depth == 0 then 1900 else 700))))
    (fun e => do record s "library" "interrupted" (← e.toMessageData.toString); return #[])
  let mut goal := g
  let mut kept := #[]
  for offer in offers do
    if kept.size >= (if depth == 0 then 12 else 6) then break
    let ty ← g.withContext (inferType offer)
    if kept.contains ty then continue
    kept := kept.push ty
    let (_, child) ← goal.withContext do goal.note (← mkFreshUserName `libraryLemma) offer
    goal := child
  if goal != g then
    -- Reconstruct the original sequent by substituting the actual checked
    -- imported proofs for the notes. No imported hypothesis is an axiom.
    ProofGraph.refinement g [goal] "algebra.library"
  record s "library" "retrieved" s!"depth {depth}, {kept.size} distinct of {offers.size}"
  return goal

private def rankedBridges (paths : Array EqualityBridge) : Array EqualityBridge :=
  let score := fun (p : EqualityBridge) =>
    10000 * difference p.left p.right + weight p.left + weight p.right
  paths.qsort fun a b => score a < score b

private partial def solve (s : AlgebraSearch) (g : MVarId) (depth limit : Nat) (chained : Bool)
    (support : Array Expr := #[]) : TacticM Bool := g.withContext do
  if !(← available limit) then return false
  if ← ProofGraph.useReady g "algebra" then
    setGoals []
    return true
  ProofGraph.visit g depth "algebra"
  if ← normalize g (← s.bank.get) then
    record s "normalization" "closed"
    return true
  if ← attempt (repairCommutation s g) then return true
  if depth <= 2 then
    if ← newLaws s g depth then
      if ← normalize g (← s.bank.get) then
        record s "structured" "closed"
        return true
  let g ← if chained && depth == 0 && (← s.rootAfterRetrieval.get).isSome then
      pure (← s.rootAfterRetrieval.get).get!
    else retrieve s g depth limit
  if depth == 0 then s.rootAfterRetrieval.set (some g)
  g.withContext do
   if ← normalize g (← s.bank.get) then
     record s "library" "closed"
     return true
   if depth ≤ 1 then
    if (← overlaps s g chained limit) > 0 then
      if ← normalize g (← s.bank.get) then
        record s "checked overlap" "closed"
        return true
   if depth > 0 then
    if ← dispatchObligation "subgoal" "algebra.residual" depth g #[] limit then
      record s "nested" "closed" s!"depth {depth}"
      return true
   let caps := if depth == 0 then #[64, 112, 176, 224] else #[64, 112]
   for cap in caps do
    if !(← available limit) then return false
    if ← ProofGraph.useReady g "algebra-round" then
      setGoals []
      return true
    let localLimit := min limit ((← IO.monoMsNow) + 3200)
    let limits : EqualityLimits := {terms := cap, matchLimit := 12000, reverse := true, work := 18500, neighbors := 24}
    let rules ← scopedRules (← s.bank.get)
    let rules := if chained then rules.reverse else rules
    let hints ← retainedTerms s g cap support
    let found ← tryCatchRuntimeEx
      (some <$> equalitySearch g limits localLimit #[] hints rules)
      (fun e => do record s "domain" "exception" (← e.toMessageData.toString); return none)
    let some result := found | continue
    record s "domain" result.stop s!"depth {depth}, cap {cap}, {result.terms.size} terms, {hints.size} requested, {result.matchCount} matches, {result.merges} merges, {result.bridges.size} bridges, specialized {result.specializations}"
    s.terms.modify fun old => (result.terms.foldl (fun seen term =>
      if seen.contains term then seen else seen.push term) old).extract 0 224
    if let some proof := result.proof then
      g.assign proof
      setGoals []
      record s "joint terms" "closed" s!"{result.terms.size} terms"
      return true
    if depth == 0 then
      if ← ProofGraph.Global.pulse g "terms" then
        setGoals []
        return true
    if depth >= 3 then continue
    let target ← g.getType
    let mut considered := 0
    for paths in (rankedBridges result.bridges).extract 0 48 do
      if considered >= 5 || !(← available limit) then break
      if paths.left == target.getAppArgs[1]! && paths.right == target.getAppArgs[2]! then continue
      let pair ← mkEq paths.left paths.right
      let factoring ← try some <$> equalityBridge pair catch _ => pure none
      let gap := factoring.map (·.gap) |>.getD pair
      if ← withoutModifyingState (isDefEq gap target) then continue
      let props ← (← localDeclarations).filterM (fun d => do
        return !(d.userName.eraseMacroScopes.toString.startsWith "libraryLemma") && (← isProp d.type))
      let schema ← abstractGap gap (props.map (·.toExpr))
      if (← s.attempted.get).contains schema.type then continue
      ProofGraph.observe "algebra.bridge" fun s => do
        let id ← s.intern schema.type "bridge"
        s.log "candidate" [("id",toJson id), ("depth",toJson depth), ("cap",toJson cap)]
        let slot ← mkFreshExprMVarAt {} {} schema.type .syntheticOpaque
        let localProof ← schema.instantiate slot gap
        let joined ← if let some bridge := factoring then bridge.close localProof else pure localProof
        completeBridge g paths joined
        s.capture g [slot.mvarId!] "algebra.bridge"
      if ← ProofGraph.Global.pulse g "bridge" #[] 5 then
        setGoals []
        return true
      considered := considered + 1
      s.attempted.modify (·.insert schema.type)
      if ← ProofGraph.useReady g "bridge" then
        setGoals []
        return true
      if ← attempt (do
        record s "repair" "generalized" (← ppExpr schema.type).pretty
        -- Try the exact typed gap before recursing.
        for law in rules.reverse do
          if ← attempt (do
            let child ← mkFreshExprSyntheticOpaqueMVar gap
            let pending ← child.mvarId!.apply law.proof
            for p in pending do p.assumption
            let proof ← instantiateMVars child
            if proof.hasMVar then return false
            check proof
            let value ← mkLambdaFVars schema.arguments proof
            if value.hasFVar || !(← isDefEq (← inferType value) schema.type) then return false
            let general ← publish s schema.type value
            let localProof ← schema.instantiate general gap
            let joined ← if let some bridge := factoring then bridge.close localProof else pure localProof
            completeBridge g paths joined
            setGoals []
            record s "application" "bridge" law.name.toString
            return true) then return true
        let helper ← mkFreshExprMVarAt {} {} schema.type .syntheticOpaque
        let proven ← if ← ProofGraph.useReady helper.mvarId! "algebra-helper" then pure true
        else if ← dispatchObligation "lemma" "algebra.bridge" (depth+1) helper.mvarId! #[] limit then
          pure true
        else do
          let (_, residual) ← helper.mvarId!.intros
          let childLimit := min limit ((← IO.monoMsNow) + 12000)
          let requested := #[paths.left, paths.right, gap.getAppArgs[1]!, gap.getAppArgs[2]!]
          let args := schema.arguments
          let fresh := (← residual.getDecl).lctx.decls.toArray.filterMap id
          let support := (requested.filter fun term =>
            (Lean.collectFVars {} term).fvarSet.toArray.all fun id => args.contains (mkFVar id)).map
            (fun term => term.replaceFVars args (fresh.map (·.toExpr)))
          tryCatchRuntimeEx (solve s residual (depth + 1) childLimit chained support)
            (fun e => do record s "repair" "interrupted" (← e.toMessageData.toString); return false)
        unless proven do
          ProofGraph.blocked helper.mvarId! depth
          return false
        let lemma ← publish s schema.type helper
        let proof ← schema.instantiate lemma gap
        let proof ← if let some bridge := factoring then bridge.close proof else pure proof
        completeBridge g paths proof
        setGoals []
        record s "repair" "specialized" lemma.constName!.toString
        return true) then return true
   return false

/-- Checked overlaps, term expansion, and recursive repair, with a root retry using the checked bank. -/
def runAlgebra (_theory : Name := .anonymous) : TacticM Unit := do
  let start ← IO.monoMsNow
  let s : AlgebraSearch := ⟨← ProofGraph.Global.deadline (start+117000), ← IO.mkRef #[], ← IO.mkRef {},
    ← IO.mkRef #[], ← IO.mkRef {}, ← IO.mkRef #[], ← IO.mkRef {}, ← IO.mkRef none⟩
  let goals ← getGoals
  let solved ← tryCatchRuntimeEx (do
    for g in goals do
      s.rootAfterRetrieval.set none
      let (_, goal) ← g.intros
      ProofGraph.refinement g [goal] "intro"
      let tower ← goal.withContext do Tower.discover
      ProofGraph.observe "tower" fun graph => do
        graph.log "tower" [("specialist",toJson (← graph.control.get).busy),("views",← Tower.describe tower)]
      if !(Tower.enabled tower `collect).isEmpty && (← attempt (tryCatchRuntimeEx (bounded 35000 do collectWord goal; pure true) (fun ex => do
          record s "word collection" "open" (← ex.toMessageData.toString)
          pure false))) then
        record s "word collection" "closed"
        continue
      let graph := ProofGraph.ext.getState (← getEnv)
      let independent ← match graph with
        | some store => do pure (store.stage == 9 && !(← store.control.get).busy)
        | none => pure false
      if independent then
        -- Preserve the original trajectory in a fresh goal. All descendants,
        -- including graph specialists, inherit the no-import setting.
        let some store := graph | throwError "missing graph"
        let cutoff := min s.endTime (start + 48000)
        let slot ← goal.withContext do mkFreshExprSyntheticOpaqueMVar (← goal.getType)
        let free : AlgebraSearch := {s with
          endTime := cutoff, bank := ← IO.mkRef #[],
          checked := ← IO.mkRef {}, terms := ← IO.mkRef #[], attempted := ← IO.mkRef {},
          rootAfterRetrieval := ← IO.mkRef none}
        let saved ← getGoals
        setGoals [slot.mvarId!]
        store.control.modify fun c => {c with noImports := true}
        store.log "libraryFreeStart" [("limit_ms",toJson (cutoff-start))]
        let ok ← try
          tryCatchRuntimeEx (solve free slot.mvarId! 0 cutoff false)
            (fun e => do record s "library-free" "exception" (← e.toMessageData.toString); return false)
        finally
          store.control.modify fun c => {c with noImports := false}
          setGoals saved
        store.log "libraryFreeEnd" [("solved",toJson ok)]
        if ok then
          let p ← instantiateMVars slot
          if p.hasMVar || p.hasSorry then throwError "incomplete no-import proof"
          goal.assign p
          continue
        if ← ProofGraph.useReady goal "before-library" then continue
        store.log "libraryRetry" [("remaining_ms",toJson (s.endTime - (← IO.monoMsNow)))]
      let retryStart ← IO.monoMsNow
      let firstLimit := if independent then min s.endTime (retryStart + 37000)
                        else min s.endTime (start + 40000)
      unless ← tryCatchRuntimeEx (solve s goal 0 firstLimit false) (fun e => do record s "search" "exception" (← e.toMessageData.toString); return false) do
        let env ← getEnv
        s.bank.modify (·.filter (fun lemma => env.contains lemma.name))
        -- note introduces the retrieved hypotheses by assigning its input.
        -- Resume the unassigned child with exactly those scoped hypotheses.
        let resume := (← s.rootAfterRetrieval.get).getD goal
        record s "fallback" "resume" s!"bank {(← s.bank.get).size}"
        unless ← solve s resume 0 s.endTime true do return false
      if let some child ← s.rootAfterRetrieval.get then
        if child != goal then ProofGraph.solved child "algebra.withLibrary"
    return true) (fun e => do record s "search" "exception" (← e.toMessageData.toString); return false)
  for g in goals do
    if solved then ProofGraph.solved g "algebra" else ProofGraph.blocked g 0
  let metrics := Json.mkObj ((← s.metrics.get).toList.map fun (k, v) => (k, toJson v))
  logInfo m!"HAMMERPP_METRICS {metrics.compress}"
  logInfo m!"HAMMERPP_TRACE {(toJson (← s.log.get)).compress}"
  unless solved do throwError "hammer++ algebra search exhausted"
  pruneSolvedGoals

elab "lean_algitp_algebra" : tactic => runAlgebra

end LeanHammerPlusPlus.AlgITP
