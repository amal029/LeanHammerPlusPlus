import Lean

open Lean Meta Elab Tactic

namespace CollectionLoop

private def emit (kind : String) (fields : List (String × Json) := []) : TacticM Unit :=
  logInfo m!"LEAN_PLANNER {(Json.mkObj (("kind", toJson kind) :: fields)).compress}"

private def showTerm (term : Expr) : TacticM Json := do
  return toJson (← ppExpr term).pretty

private def equality (type : Expr) : MetaM (Expr × Expr × Expr) := do
  let type ← instantiateMVars type
  unless type.isAppOfArity ``Eq 3 do
    throwError "expected an equality, got {type}"
  let args := type.getAppArgs
  return (args[0]!, args[1]!, args[2]!)

private def splitProduct (mul term : Expr) : Option (Expr × Expr) :=
  match term with
  | .app (.app op left) right => if op == mul then some (left, right) else none
  | _ => none

private partial def factors (mul correction term : Expr) : List Expr :=
  if term == correction then
    [term]
  else
    match splitProduct mul term with
    | some (left, right) => factors mul correction left ++ factors mul correction right
    | none => [term]

private def word (mul : Expr) : List Expr → MetaM Expr
  | [] => throwError "cannot form an empty word"
  | [factor] => pure factor
  | factor :: rest => return mkApp2 mul factor (← word mul rest)

private def subgoal (left right : Expr) : MetaM Expr := do
  mkFreshExprSyntheticOpaqueMVar (← mkEq left right)

private def checkedProof (mvar : Expr) : MetaM Expr := do
  let proof ← instantiateMVars mvar
  if proof.hasExprMVar then
    throwError "an obligation still contains unassigned metavariables"
  unless ← isDefEq (← inferType proof) (← inferType mvar) do
    throwError "the constructed proof does not match its obligation"
  return proof

private def dischargeAssoc (goal : Expr) (assoc : TSyntax `ident) : TacticM Expr := do
  let pending ← getGoals
  try
    setGoals [goal.mvarId!]
    evalTactic (← `(tactic| simp only [$assoc:ident]))
    unless (← getUnsolvedGoals).isEmpty do
      throwError "associativity left a nontrivial goal"
    checkedProof goal
  finally
    setGoals pending

private def applyClosed (target : Expr) (proof : Expr) : TacticM (Option Expr) := do
  let saved ← Tactic.saveState
  let success ← try
    let remaining ← target.mvarId!.apply proof
    if remaining.isEmpty then
      pure (some (← checkedProof target))
    else
      pure none
  catch _ =>
    pure none
  if success.isNone then
    saved.restore
  return success

private structure Config where
  mul : Expr
  carrier : Expr
  assoc : TSyntax `ident
  assocProof : Expr
  high : Expr
  low : Expr
  correction : Expr
  seedProof : Expr
  centralProof : Expr
  order : List Expr

private structure Helper where
  count : Nat
  proof : Expr

private structure Search where
  helpers : Array Helper := #[]
  moves : Nat := 0
  blockHelpers : Nat := 0
  cacheHits : Nat := 0
  centralUses : Nat := 0
  seedUses : Nat := 0

private def centrality (mul carrier correction : Expr) : TacticM Expr := do
  let hypotheses ← getLCtx
  withLocalDeclD `factor carrier fun factor => do
    let goal ← subgoal (mkApp2 mul correction factor) (mkApp2 mul factor correction)
    let generalized ← mkForallFVars #[factor] (← inferType goal)
    emit "generalized_central_goal" [("type", ← showTerm generalized)]
    for decl in hypotheses do
      if ← isProp decl.type then
        if let some proof ← applyClosed goal (.fvar decl.fvarId) then
          let generalized ← mkLambdaFVars #[factor] proof
          emit "generalized_helper" [
            ("law", toJson decl.userName.toString),
            ("type", ← showTerm (← inferType generalized))]
          return generalized
    throwError "no local law certifies the proposed central factor: {correction}"

private def rank (cfg : Config) (factor : Expr) : Nat :=
  cfg.order.idxOf factor

private def firstInversion (cfg : Config) (xs : List Expr) : Option (Nat × Expr × Expr) :=
  (xs.zip xs.tail).zipIdx.findSome? fun ((a, b), index) =>
    if rank cfg a > rank cfg b then some (index, a, b) else none

private def direct (cfg : Config) (goal : Expr) (state : Search) : TacticM (Option Search) := do
  if let some proof ← applyClosed goal cfg.seedProof then
    emit "used_seed_helper" [("goal", ← showTerm (← inferType proof))]
    return some { state with seedUses := state.seedUses + 1 }
  let (_, left, _) ← equality (← inferType goal)
  if let some (c, factor) := splitProduct cfg.mul left then
    if c == cfg.correction then
      if let some proof ← applyClosed goal (mkApp cfg.centralProof factor) then
        emit "used_generalized_helper" [("goal", ← showTerm (← inferType proof))]
        return some { state with centralUses := state.centralUses + 1 }
  return none

private def withBlockSchema (cfg : Config) (count : Nat)
    (prove : Config → Array Expr → Expr → TacticM (Expr × Search)) :
    TacticM (Expr × Search) :=
  withLocalDeclD `a cfg.carrier fun a =>
  withLocalDeclD `b cfg.carrier fun b =>
  withLocalDeclD `c cfg.carrier fun c => do
    let swapType ← mkEq (mkApp2 cfg.mul a b) (← word cfg.mul [b, a, c])
    let commuteType ← withLocalDeclD `z cfg.carrier fun z => do
      mkForallFVars #[z] (← mkEq (mkApp2 cfg.mul c z) (mkApp2 cfg.mul z c))
    withLocalDeclD `swap swapType fun swap =>
    withLocalDeclD `commute commuteType fun commute => do
      let left ← word cfg.mul (List.replicate count a ++ [b])
      let right ← word cfg.mul (b :: (List.replicate count a ++ List.replicate count c))
      let goal ← subgoal left right
      let arguments := #[cfg.carrier, cfg.mul, cfg.assocProof, a, b, c, swap, commute]
      let schema := { cfg with high := a, low := b, correction := c, seedProof := swap,
                               centralProof := commute, order := [b, a, c] }
      prove schema arguments goal

private partial def solve (cfg : Config) (goal : Expr) (state : Search)
    (depth : Nat) : TacticM Search := goal.mvarId!.withContext do
  let target ← instantiateMVars (← goal.mvarId!.getType)
  emit "goal" [("depth", toJson depth), ("type", ← showTerm target)]
  if let some solved ← direct cfg goal state then
    return solved
  let (_, left, right) ← equality target
  let lhs := factors cfg.mul cfg.correction left
  let rhs := factors cfg.mul cfg.correction right
  if lhs == rhs then
    discard <| dischargeAssoc goal cfg.assoc
    emit "closed_by_associativity" [("depth", toJson depth)]
    return state
  if state.moves >= 96 || depth >= 12 then
    emit "open" [("reason", toJson "search bound"), ("type", ← showTerm target)]
    throwError "collection loop reached its search bound"
  let some (index, a, b) := firstInversion cfg lhs
    | do
      emit "open" [("reason", toJson "no orientable factor pair"), ("type", ← showTerm target)]
      throwError "no orientable factor pair in {left}"

  let isSeed := a == cfg.high && b == cfg.low
  unless isSeed || a == cfg.correction do
    emit "open" [("reason", toJson "no checked pair rule"), ("first", ← showTerm a),
                 ("second", ← showTerm b), ("type", ← showTerm target)]
    throwError "no checked move for {a} and {b}"

  let run := ((lhs.take (index + 1)).reverse.takeWhile (· == a)).length
  -- A helper may first ask for a strictly smaller block; pair moves stay
  -- available when the selected run covers the entire current goal.
  let count := if isSeed && run + 1 < lhs.length then run else 1
  let pre := lhs.take (index + 1 - count)
  let post := lhs.drop (index + 2)
  let old ← word cfg.mul (List.replicate count a ++ [b])
  let replacement := if isSeed then
      b :: (List.replicate count a ++ List.replicate count cfg.correction)
    else [b, a]
  let new ← word cfg.mul replacement
  let localGoal ← subgoal old new
  let localType ← inferType localGoal
  emit "proposed_move" [
    ("depth", toJson depth), ("width", toJson (count + 1)),
    ("obligation", ← showTerm localType)]

  let state := { state with moves := state.moves + 1 }
  let state ← if count == 1 then
    solve cfg localGoal state (depth + 1)
  else do
    let (helper, state) ← if let some cached := state.helpers.find? (·.count == count) then do
      emit "reused_helper" [("id", toJson cached.count), ("type", ← showTerm localType)]
      pure (cached, { state with cacheHits := state.cacheHits + 1 })
    else do
      let (general, state) ← withBlockSchema cfg count fun schema args blockGoal => do
        let expected ← mkForallFVars args (← inferType blockGoal)
        unless !expected.hasFVar && !expected.hasExprMVar do
          throwError "block helper statement retains a local dependency"
        emit "generalized_block_goal" [("id", toJson count), ("type", ← showTerm expected)]
        let state ← solve schema blockGoal state (depth + 1)
        let proof ← mkLambdaFVars args (← checkedProof blockGoal)
        unless !proof.hasFVar && !proof.hasExprMVar do
          throwError "block helper proof retains a local dependency"
        unless ← isDefEq (← inferType proof) expected do
          throwError "block helper does not prove its generalized statement"
        emit "checked_block_helper" [("id", toJson count), ("type", ← showTerm expected)]
        return (proof, state)
      let helper : Helper := ⟨count, general⟩
      pure (helper, { state with helpers := state.helpers.push helper,
                                 blockHelpers := state.blockHelpers + 1 })
    let args := #[cfg.carrier, cfg.mul, cfg.assocProof, cfg.high, cfg.low, cfg.correction,
                  cfg.seedProof, cfg.centralProof]
    unless (← applyClosed localGoal (mkAppN helper.proof args)).isSome do
      throwError "the generalized helper does not specialize to {localType}"
    emit "specialized_block_helper" [("id", toJson helper.count), ("type", ← showTerm localType)]
    pure state
  let proof ← checkedProof localGoal

  let grouped ← word cfg.mul (pre ++ [old] ++ post)
  let after ← word cfg.mul (pre ++ [new] ++ post)
  let rearrangement ← subgoal left grouped
  let regroup ← dischargeAssoc rearrangement cfg.assoc
  let context ← withLocalDeclD `factor cfg.carrier fun hole => do
    mkLambdaFVars #[hole] (← word cfg.mul (pre ++ [hole] ++ post))
  let liftProof ← mkAppM ``congrArg #[context, proof]
  let next ← subgoal after right
  let continuation ← mkEqTrans liftProof next
  goal.mvarId!.assign (← mkEqTrans regroup continuation)
  emit "applied_move" [("depth", toJson depth), ("remaining", ← showTerm (← inferType next))]
  let state ← solve cfg next state depth
  discard <| checkedProof goal
  return state

elab "collection_loop " mul:ident assoc:ident seed:ident : tactic => withMainContext do
  let root ← getMainGoal
  let operation ← elabTerm mul none
  let assocProof ← elabTerm assoc none
  let seedProof ← elabTerm seed none
  let (carrier, source, replacement) ← equality (← inferType seedProof)
  let some (high, low) := splitProduct operation source
    | throwError "the seed must start with a product of two factors"
  let some (first, tail) := splitProduct operation replacement
    | throwError "the seed must supply a swapped prefix"
  let some (second, correction) := splitProduct operation tail
    | throwError "the swapped prefix must have a correction factor"
  unless first == low && second == high do
    throwError "the seed proof does not swap its two factors"
  let (_, _, rhs) ← equality (← root.getType)
  let order := (factors operation correction rhs).eraseDups
  let general ← centrality operation carrier correction
  let cfg : Config := ⟨operation, carrier, assoc, assocProof, high, low, correction, seedProof, general, order⟩
  let state ← solve cfg (mkMVar root) {} 0
  replaceMainGoal []
  emit "solved" [
    ("moves", toJson state.moves), ("block_helpers", toJson state.blockHelpers),
    ("cache_hits", toJson state.cacheHits), ("central_uses", toJson state.centralUses),
    ("seed_uses", toJson state.seedUses)]

end CollectionLoop
