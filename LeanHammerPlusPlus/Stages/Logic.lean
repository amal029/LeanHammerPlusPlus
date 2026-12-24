import LeanHammerPlusPlus.Unified
import LeanHammerPlusPlus.Generalize
import LeanHammerPlusPlus.InductiveCore
import LeanHammerPlusPlus.AlgITP.Equality
import LeanHammerPlusPlus.ProofGraph
open Lean Meta Elab Tactic
open LeanHammerPlusPlus.ProofGraph

namespace LeanHammerPlusPlus.Stages.Logic

private structure Event where
  rule : String
  goal : String
  success : Bool
  detail : String := ""
  deriving ToJson

private structure Search where
  events : IO.Ref (Array Event)
  attempts : IO.Ref Nat
  helpers : Bool
  checked : IO.Ref (Array Name)
  attempted : IO.Ref (Std.HashSet Expr)
  limit : Nat

private def observe (s : Search) (e : Event) : TacticM Unit :=
  do
  let step ← s.attempts.get
  LeanHammerPlusPlus.AlgITP.logSearchEvent <| Json.mkObj [
    ("phase", toJson ("hard." ++ e.rule)), ("status", toJson (if e.success then "accepted" else "open")),
    ("detail", toJson e.detail), ("gap", toJson e.goal), ("step", toJson step)]
  s.events.modify fun xs => if xs.size < 1200 then xs.push e else xs

private def locals : MetaM (Array LocalDecl) := do
  let mut ds := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then ds := ds.push d
  pure ds

private def fits (x ty : Expr) : MetaM Bool := withoutModifyingState do
  try isDefEq (← inferType x) ty catch _ => pure false

private partial def subterms (t : Expr) (xs : Array Expr := #[]) : Array Expr := Id.run do
  if xs.size ≥ 160 then return xs
  let xs := if t.hasLooseBVars || t.hasMVar || xs.contains t then xs else xs.push t
  match t with
  | .app f a => return subterms a (subterms f xs)
  | .forallE _ t v _ | .lam _ t v _ => return subterms v (subterms t xs)
  | .letE _ t v b _ => return subterms b (subterms v (subterms t xs))
  | .mdata _ t | .proj _ _ t => return subterms t xs
  | _ => return xs

private partial def apps (values : Array Expr) (e : Expr) (depth : Nat) : MetaM (Array Expr) := do
  if depth == 0 then return #[]
  let t ← whnf (← inferType e)
  let .forallE _ domain _ _ := t | return #[]
  let mut result := #[]
  for x in values do
    if ← fits x domain then
      let next := mkApp e x
      result := (result.push next) ++ (← apps values next (depth - 1))
      if result.size ≥ 24 then break
  return result

private def candidateNumbers (ty : Expr) (values : Array Expr) : MetaM (Array Expr) := do
  if ← isDefEq ty (mkConst ``Nat) then
    let mut out := #[mkNatLit 0, mkNatLit 1, mkNatLit 2]
    for a in values do
      out := out.push (mkApp (mkConst ``Nat.succ) a)
      for b in values do
        if a != b && out.size < 36 then out := out.push (mkApp2 (mkConst ``Nat.max) a b)
    return out
  if ty.isConstOf `Real || ty.isConstOf `Rat then
    let lits ← (#[0,1,2,3] : Array Nat).mapM (fun n =>
      mkAppOptM ``OfNat.ofNat #[some ty, some (mkNatLit n), none])
    let mut out := lits
    for a in values do
      for b in lits.extract 2 4 do
        out := out.push (← mkAppM ``HDiv.hDiv #[a, b])
      for b in values do
        if a != b && out.size < 45 then out := out.push (← mkAppM ``min #[a,b])
    return out
  return #[]

private def chooseWitness (g : MVarId) (ty p w : Expr) : TacticM Unit := do
  let body ← mkFreshExprSyntheticOpaqueMVar (mkApp p w)
  g.assign (← mkAppOptM ``Exists.intro #[some ty, some p, some w, some body])
  setGoals [body.mvarId!]

private def localClosure : TacticM Unit := do
  evalTactic (← `(tactic|
    first
    | assumption
    | rfl
    | (solve_by_elim (maxDepth := 4))
    | (simp_all <;> done)
    | omega
    | (grind (splits := 2) (ematch := 2) only [])
  ))

private def publish (helper : MVarId) (type : Expr) : TacticM Expr := do
  let value ← instantiateMVars (.mvar helper)
  unless ← isDefEq (← inferType value) type do throwError "helper type mismatch"
  check value
  if value.hasMVar || value.hasSorry then throwError "helper has unresolved proof obligations"
  let name ← mkAuxDeclName `generated_helper
  let levels := ((collectLevelParams {} type).collect value).params.toList
  addDecl (.thmDecl {name, levelParams := levels, type, value})
  LeanHammerPlusPlus.AlgITP.archiveHelper name
  pure (mkConst name (levels.map mkLevelParam))

private def quotientIntro (binary : Bool) : TacticM Unit := do
  if binary then
    evalTactic (← `(tactic| refine ⟨Quotient.lift₂ ?_ ?_, ?_⟩))
  else
    evalTactic (← `(tactic| refine ⟨Quotient.lift ?_ ?_, ?_⟩))
  let gs ← getGoals
  if let some spec := gs.getLast? then
    setGoals (spec :: gs.dropLast)

private def within (k : Nat) (task : TacticM α) : TacticM α := do
  let now ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := k * 1000 }) task

private def probe (t : TacticM Unit) : TacticM Bool := do
  let saved ← Tactic.saveState
  let old ← Core.getMessageLog
  let success ← tryCatchRuntimeEx (do
    t
    pruneSolvedGoals
    return (← getGoals).isEmpty) (fun _ => pure false)
  if success then
    Core.setMessageLog old
    return true
  saved.restore
  return false

private def admissibleMajor (d : LocalDecl) : MetaM Bool := do
  let type ← whnf d.type
  let some name := type.getAppFn.constName? | return false
  let some (.inductInfo info) := (← getEnv).find? name | return false
  let args := type.getAppArgs
  let indices := args.extract info.numParams (info.numParams + info.numIndices)
  if indices.any (!·.isFVar) || indices.toList.eraseDups.length != indices.size then return false
  for i in indices do
    if (args.extract 0 info.numParams).any (·.containsFVar i.fvarId!) then return false
  return true

private def reduceIndexed : TacticM Unit := do
  evalTactic (← `(tactic| simp_all))

private def dispatchLaw : TacticM Unit := do
  evalTactic (← `(tactic|
    first
    | assumption | rfl
    | (apply Quotient.sound <;> assumption)
    | (apply Subsingleton.elim)
    | (grind (splits := 4) (ematch := 5) only [])))

/-- A stored theorem can re-enter the search only by typed specialization.
    Failed branches may have restored the environment, so recheck visibility. -/
private def applyBank (s : Search) (g : MVarId) : TacticM Bool := probe do
  g.withContext do
    let mut rules : SimpTheorems := {}
    let env ← getEnv
    let mut count := 0
    for key in (← s.checked.get).reverse do
      if !env.contains key then continue
      if ← probe (do setGoals (← g.apply (← mkConstWithFreshMVarLevels key)); evalTactic (← `(tactic| all_goals assumption))) then
        observe s ⟨"specialize", (← ppExpr (← g.getType)).pretty, true, key.toString⟩
        return
      try rules ← rules.addConst key catch _ => pure ()
      count := count + 1
      if count >= 18 then break
    if count == 0 then throwError "empty bank"
    let ctx ← Simp.mkContext {maxSteps := 280} #[rules] (← getSimpCongrTheorems)
    let (next, _) ← simpTarget g ctx
    if let some child := next then
      setGoals [child]
      if !(← probe reduceIndexed) then dispatchLaw
    else setGoals []
    observe s ⟨"specialize", (← ppExpr (← g.getType)).pretty, true, s!"simp bank {count}"⟩

private def tryInduction (s : Search) (g : MVarId) : TacticM Bool := do
  let (_, child) ← g.intros
  child.withContext do
    setGoals [child]
    if ← probe reduceIndexed then return true
    if ← applyBank s child then return true
    for (major, recursor) in ← LeanHammerPlusPlus.InductiveCore.inductionChoices child do
      unless recursor && (← admissibleMajor major) do continue
      for gen in [true,false] do
        if ← probe (do
          let gs ← LeanHammerPlusPlus.InductiveCore.split child major true gen
          refinement child gs "helper.induction"
          for split in gs do
            let (_, body) ← split.intros
            setGoals [body]
            if ← probe reduceIndexed then continue
            if ← applyBank s body then continue
            throwError "open induction branch"
          setGoals []) then return true
    return false

private def remember (s : Search) (statement : Expr) (hole : MVarId) : TacticM Expr := do
  let proof ← publish hole statement
  s.checked.modify (·.push proof.constName!)
  observe s ⟨"checked lemma", (← ppExpr statement).pretty, true, proof.constName!.toString⟩
  return proof

private def liftedInduction (s : Search) (g : MVarId) : TacticM Bool := probe do
  setGoals [g]
  reduceIndexed
  pruneSolvedGoals
  if (← getGoals).isEmpty then return
  let goal ← getMainGoal
  if ← applyBank s goal then return
  for p in ← LeanHammerPlusPlus.InductiveCore.liftedResiduals goal do
    if (← s.attempted.get).contains p.type then continue
    s.attempted.modify (·.insert p.type)
    proposal p.type p.origin 0
    observe s ⟨"abstract residual", (← ppExpr p.type).pretty, true, p.origin⟩
    let saved ← Tactic.saveState
    let hole ← mkFreshExprMVarAt {} {} p.type .syntheticOpaque
    if ← tryInduction s hole.mvarId! then
      discard <| remember s p.type hole.mvarId!
      setGoals [goal]
      if ← applyBank s goal then return
    saved.restore
  throwError "no sufficient induction lemma"

/-- Close a proper child under all its hypotheses *before* proving it.
    This also works for the specification of a data-valued witness. -/
private def checkedChild (s : Search) (g : MVarId) (via : String) : TacticM Bool := probe do
  let target ← instantiateMVars (← g.getType)
  if target.hasMVar || !(← isProp target) then throwError "undetermined child"
  let props ← (← locals).filterM fun d => isProp d.type
  let schema ← LeanHammerPlusPlus.abstractGap target (props.map (·.toExpr))
  if (← s.attempted.get).contains schema.type then throwError "already tried"
  s.attempted.modify (·.insert schema.type)
  proposal schema.type via 0
  observe s ⟨"generalized child", (← ppExpr schema.type).pretty, true, via⟩
  let hole ← mkFreshExprMVarAt {} {} schema.type .syntheticOpaque
  let (_, child) ← hole.mvarId!.intros
  setGoals [child]
  if !(← probe (within 8500 dispatchLaw)) then
    unless ← probe (within 6000 localClosure) do throwError "generalization open"
  let value ← remember s schema.type hole.mvarId!
  let specialized ← schema.instantiate value target
  check specialized
  g.assign specialized
  setGoals []
  observe s ⟨"specialize", (← ppExpr target).pretty, true, value.constName!.toString⟩

/-- Find function witnesses from local totality or surjectivity statements. -/
private def choiceWitness (g : MVarId) (ty pred : Expr) (h : LocalDecl) : TacticM String := do
  let .forallE _ dom _ _ ← whnf h.type | throwError "no quantified choice"
  let (fn, spec) ← withLocalDeclD `input dom fun a => do
    let p := mkApp h.toExpr a
    unless (← whnf (← inferType p)).isAppOf ``Exists do throwError "no existence premise"
    let val ← mkAppM ``Classical.choose #[p]
    let law ← mkAppM ``Classical.choose_spec #[p]
    return (← mkLambdaFVars #[a] val, ← mkLambdaFVars #[a] law)
  unless ← fits fn ty do throwError "unrelated domain"
  chooseWitness g ty pred fn
  let child ← getMainGoal
  let (_,body) ← child.note (← mkFreshUserName `choiceSpec) spec
  setGoals [body]
  return (← ppExpr fn).pretty

private partial def solve (s : Search) (g : MVarId) (depth : Nat) (via := "root") : TacticM Unit := do
  if ← g.isAssigned then return
  if depth == 0 then throwError "depth limit"
  if (← IO.monoMsNow) >= s.limit then throwError "planner deadline"
  if ← LeanHammerPlusPlus.ProofGraph.useReady g "hard" then return
  if ← LeanHammerPlusPlus.ProofGraph.Global.pulse g "hard" #[] 18 then return
  LeanHammerPlusPlus.ProofGraph.visit g (14 - depth) via
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let t ← whnf target
    let ds ← locals
    let values := ds.map (·.toExpr)
    let description := (← ppExpr target).pretty
    let attempt (rule : String) (f : TacticM String) : TacticM Bool := do
      let count ← s.attempts.get
      if count ≥ 1600 then throwError "search node limit"
      s.attempts.set (count + 1)
      let checkpoint ← Tactic.saveState
      try
        setGoals [g]
        let detail ← f
        pruneSolvedGoals
        let pending ← getGoals
        if pending.contains g then throwError "rule made no refinement"
        refinement g pending rule
        for p in pending do
          if pending.length > 1 then
            LeanHammerPlusPlus.ProofGraph.observe "sibling" fun store => do
              if (← p.getType).hasMVar && (← pending.anyM fun x => x.isAssigned) then
                store.capture g pending (rule ++ ".resolved")
          solve s p (depth - 1) rule
        unless ← g.isAssigned do throwError "incomplete proof"
        solved g rule
        observe s ⟨rule, description, true, detail⟩
        return true
      catch e =>
        checkpoint.restore
        observe s ⟨rule, description, false, (← e.toMessageData.toString).take 640 |>.toString⟩
        return false
    if t.isForall then
      if ← attempt "intro" (do
        let (_, child) ← g.intros
        setGoals [child]
        pure "") then return
    if t.isAppOfArity ``Iff 2 || t.isAppOfArity ``And 2 then
      if ← attempt "logical construction" (do
        evalTactic (← `(tactic| first | (rfl; done) | constructor))
        pure "") then return
    if !(← s.checked.get).isEmpty then
      if ← applyBank s g then return
    if via == "induction" && t.isAppOfArity ``Eq 3 then
      if ← probe (within 24000 (do
        unless ← liftedInduction s g do throwError "lift open")) then return
    if via != "root" && via != "intro" && s.helpers && (← s.attempted.get).size < 90 then
      if ← checkedChild s g via then return
    if ← attempt "local closure" (localClosure *> pure "") then return
    if via == "intro" || via == "root" then
      if ← probe (do setGoals [g]; within 15000 dispatchLaw) then return
    if t.isAppOfArity ``Eq 3 then
      let args := t.getAppArgs
      if (← withReducible (whnf args[0]!)).isAppOf ``Quotient then
        if ← attempt "quotient soundness" (do
          setGoals (← g.apply (← mkConstWithFreshMVarLevels ``Quotient.sound))
          pure "") then return
    if t.isAppOfArity ``Exists 2 && t.getAppArgs[0]!.isAppOf ``Subtype then
      let ty := t.getAppArgs[0]!
      let carrier := ty.getAppArgs[0]!
      let pred := ty.getAppArgs[1]!
      if carrier.isAppOf ``Prod then
        for d in ds do
          if !d.type.isForall || !(← isProp d.type) then continue
          for f in ds do
            if !f.type.isForall || (← isProp f.type) then continue
            for x in values do
              for image in ← apps #[x] f.toExpr 1 do
                for w in ← apps #[image] d.toExpr 1 do
                  if !(← whnf (← inferType w)).isAppOf ``Exists then continue
                  for rev in [false,true] do
                    if ← attempt "subtype witness" (do
                      let val ← mkAppM ``Classical.choose #[w]
                      let hv ← mkAppM ``Classical.choose_spec #[w]
                      let pair ← mkAppM ``Prod.mk (if rev then #[val,x] else #[x,val])
                      unless ← fits pair carrier do throwError "pair has wrong type"
                      let proof ← if ← fits hv (mkApp pred pair) then pure hv else mkEqSymm hv
                      unless ← fits proof (mkApp pred pair) do throwError "constraint mismatch"
                      let witness ← mkAppOptM ``Subtype.mk #[some carrier, some pred, some pair, some proof]
                      chooseWitness g ty t.getAppArgs[1]! witness
                      pure (← ppExpr witness).pretty) then return
    if t.isAppOfArity ``Exists 2 && t.getAppArgs[0]!.isForall then
      for d in ds do
        if d.type.isForall && (← isProp d.type) then
          if ← attempt "function witness" (choiceWitness g t.getAppArgs[0]! t.getAppArgs[1]! d) then return
    for d in ds do
      let dt ← whnf d.type
      if [some ``Exists, some ``And, some ``Or, some ``False].contains dt.getAppFn.constName? then
        if ← attempt "eliminate local premise" (do
          let branches ← g.cases d.fvarId
          setGoals (branches.toList.map (·.mvarId))
          pure d.userName.toString) then return
    if t.isAppOfArity ``Exists 2 || t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Iff 2 || t.isAppOfArity ``And 2 then
      for d in ds do
        for a in ← apps values d.toExpr 3 do
          let ty ← whnf (← inferType a)
          if ty.isAppOfArity ``Exists 2 && !(← values.anyM (fun v => fits v ty)) then
            if ← attempt "derive local existential" (do
              let (_, child) ← g.note (← mkFreshUserName `derived) a
              setGoals [child]
              pure (← ppExpr a).pretty) then return
    if t.isAppOfArity ``Exists 2 then
      let #[ty, pred] := t.getAppArgs | throwError "bad exists type"
      let unfolded ← withReducible (whnf ty)
      if s.helpers && (← isProp ty) then
        if ← attempt "generalize and prove witness lemma" (do
          let premises ← ds.filterM (fun d => isProp d.type)
          let schema ← LeanHammerPlusPlus.abstractGap ty (premises.map (·.toExpr))
          let statement := schema.type
          proposal statement "witness" 0
          let proof ← mkFreshExprMVarAt {} {} statement .syntheticOpaque
          solve s proof.mvarId! (depth - 1) "witness proof"
          let auxiliary ← remember s statement proof.mvarId!
          chooseWitness g ty pred (← schema.instantiate auxiliary ty)
          pure s!"{auxiliary.constName!}: {(← ppExpr statement).pretty}") then return
      if let .forallE _ dom body _ := unfolded then
        if (← withReducible (whnf dom)).isAppOf ``Quotient then
          if ← attempt "binary quotient lift" (quotientIntro true *> pure "") then return
          if ← attempt "unary quotient lift" (quotientIntro false *> pure "") then return
        if let .forallE _ _ _ _ := body then pure ()
      let mut candidates ← values.filterM (fun x => fits x ty)
      for x in subterms target do
        if candidates.size < 24 && !candidates.contains x && (← fits x ty) then
          candidates := candidates.push x
      let numeric ← try candidateNumbers ty candidates catch e => do
        observe s ⟨"numeric error",description,false,← e.toMessageData.toString⟩
        pure #[]
      if !numeric.isEmpty then observe s ⟨"numeric candidates",description,true,s!"{numeric.size}"⟩
      candidates := numeric ++ candidates
      for d in ds do
        if candidates.size < 36 then
          for a in ← apps values d.toExpr 2 do
            if !candidates.contains a && (← fits a ty) then candidates := candidates.push a
      for w in candidates.toList.take 36 do
        if ← attempt "typed witness" (chooseWitness g ty pred w *> pure (← ppExpr w).pretty) then return
      if ty.isForall then
        if ← attempt "dependent witness synthesis" (do
          evalTactic (← `(tactic| refine ⟨?_, ?_⟩))
          let gs ← getGoals
          if let some spec := gs.getLast? then setGoals (spec :: gs.dropLast)
          pure "") then return
    for d in ds.reverse do
      let dt ← whnf d.type
      if let some ind := dt.getAppFn.constName? then
        if target.containsFVar d.fvarId && ((← getEnv).find? ind).any (fun ci => match ci with | .inductInfo v => v.isRec | _ => false) then
          if !(← admissibleMajor d) then
            observe s ⟨"index blocker", description, false, (← ppExpr dt).pretty⟩
            if depth >= 9 && target.containsFVar d.fvarId && ind != ``Nat then
              if ← attempt "indexed cases" (do
                  setGoals (← LeanHammerPlusPlus.InductiveCore.split g d false false)
                  pure d.userName.toString) then return
            continue
          if ← attempt "induction" (do
              let children ← try LeanHammerPlusPlus.InductiveCore.split g d true true
                catch _ => LeanHammerPlusPlus.InductiveCore.split g d true false
              setGoals children
              pure d.userName.toString) then return
    if ← LeanHammerPlusPlus.ProofGraph.useReady g "hard" then return
    blocked g (14 - depth)
    throwError "typed search left open"

def runHard (helpers := true) : TacticM Unit := do
  let s := ⟨← IO.mkRef #[], ← IO.mkRef 0, helpers, ← IO.mkRef #[], ← IO.mkRef {}, ← LeanHammerPlusPlus.ProofGraph.Global.deadline ((← IO.monoMsNow)+114000)⟩
  let gs ← getGoals
  let answer ← try
      for g in gs do solve s g 14
      pure (none : Option Exception)
    catch e => pure (some e)
  logInfo m!"HARD_TRACE {(toJson (← s.events.get)).compress}"
  logInfo m!"HARD_ATTEMPTS {← s.attempts.get}"
  if let some e := answer then
    if let .internal id _ := e then
      throwError "typed search stopped in {← id.getName} after {← s.attempts.get} attempts"
    throw e

end LeanHammerPlusPlus.Stages.Logic
