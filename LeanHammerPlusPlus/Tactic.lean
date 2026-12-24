import LeanHammerPlusPlus.Stages.StageHammer
import Lean.Meta.Tactic.TryThis

/-!
Interactive front end for the Stage 9 planner. Everything here works with
Lean alone. Importing Hammer enables the optional cooperating branch.
-/
open Lean Meta Elab Tactic

register_option hammerPlusPlus.timeoutMs : Nat := {
  defValue := 10000
  descr := "Time budget in milliseconds for one hammer++ search."
}
register_option hammerPlusPlus.stock : Bool := {
  defValue := true
  descr := "Allow the cooperating LeanHammer branch if Hammer is imported."
}
register_option hammerPlusPlus.quick : Bool := {
  defValue := true
  descr := "Try cheap closing tactics before the typed planner."
}

namespace LeanHammerPlusPlus.Interactive

private def completed (g : MVarId) : TacticM Expr := g.withContext do
  pruneSolvedGoals
  unless (← getGoals).isEmpty && (← g.isAssigned) do
    throwError "hammer++ left open goals"
  let p ← instantiateMVars (mkMVar g)
  if p.hasMVar || p.hasSorry then throwError "hammer++ produced an incomplete proof"
  unless ← isDefEq (← inferType p) (← g.getType) do
    throwError "hammer++ returned a proof of another proposition"
  checkWithKernel p
  return p

/-- Keep the exact syntax of successful short proofs for the editor action. -/
private def quick (g : MVarId) (stop : Nat) : TacticM (Option (TSyntax `tactic)) := do
  let options ← getOptions
  unless hammerPlusPlus.quick.get options do return none
  let candidates ← pure #[← `(tactic| assumption), ← `(tactic| rfl),
    ← `(tactic| simp), ← `(tactic| ac_rfl), ← `(tactic| simp_all), ← `(tactic| omega)]
  for tac in candidates do
    checkSystem "hammer++"
    if (← IO.monoMsNow) >= stop then break
    let saved ← Tactic.saveState
    let ok ← tryCatchRuntimeEx (do
      let now ← IO.getNumHeartbeats
      withTheReader Core.Context (fun c => {c with initHeartbeats := now, maxHeartbeats := 15000000}) do
        evalTactic tac
        discard <| completed g
        pure true) (fun _ => pure false)
    if ok then return some tac
    saved.restore
  return none

/-- Never recommend an expression containing the planner's private helper
    names unless the suggestion also re-elaborates in the initial context. -/
private def suggest (ref : Syntax) (saved : Tactic.SavedState) (g : MVarId) (proof : Expr)
    (script : Option (TSyntax `tactic)) : TacticM Unit := do
  if let some tac := script then
    Meta.Tactic.TryThis.addSuggestion ref tac
    return
  let mut candidates := #[← `(tactic| solve_by_elim)]
  if proof.isAppOf ``Exists.intro then
    let witness ← Meta.Tactic.TryThis.delabToRefinableSyntax proof.getAppArgs[2]!
    candidates := candidates ++ #[← `(tactic| exact ⟨$witness, by omega⟩),
      ← `(tactic| exact ⟨$witness, by simp_all⟩)]
  let mut defs := #[]
  for n in (← g.getType).getUsedConstants do
    if (← getEnv).getModuleIdxFor? n |>.isSome then continue
    if let some (.defnInfo _) := (← getEnv).find? n then defs := defs.push (mkIdent n)
  if !defs.isEmpty then
    for (d, recursive) in (← InductiveCore.inductionChoices g).extract 0 3 do
      if !recursive || d.userName.hasMacroScopes then continue
      let x := mkIdent d.userName
      candidates := candidates.push (← `(tactic| induction $x:ident <;> simp_all [$[$defs:ident],*]))
  candidates := candidates.push (← `(tactic| grind))
  for tac in candidates do
    if ← Meta.Tactic.TryThis.isValidTactic saved (← `(tactic| ($tac:tactic; done))) then
      Meta.Tactic.TryThis.addSuggestion ref tac
      return
  try
    Meta.Tactic.TryThis.addExactSuggestion ref proof (checkState? := some saved)
  catch _ =>
    logInfoAt ref "The checked proof uses generated terms that could not be printed for replay. Keep hammer++ to reconstruct it."

private def close (ref : Syntax) (suggestion : Bool) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let original ← Tactic.saveState
  let messages ← Core.getMessageLog
  let options ← getOptions
  let budget := hammerPlusPlus.timeoutMs.get options
  if budget == 0 then throwError "hammerPlusPlus.timeoutMs must be positive"
  let stop := (← IO.monoMsNow) + budget
  let stock := hammerPlusPlus.stock.get options &&
    (← getEnv).header.moduleNames.contains `Hammer
  let script ← quick g stop
  if script.isNone then
    if (← IO.monoMsNow) >= stop then throwError "hammer++ reached the time limit"
    withOptions (fun o => (o.set `hammerPlusPlus.deadlineMs stop).set `hammer.singleTacticParallel true) do
      Stages.cooperate stock stop
  let proof ← completed g
  Core.setMessageLog messages
  if suggestion then
    try suggest ref original g proof script
    catch _ =>
      checkSystem "hammer++?"
      logInfoAt ref "Proof checked. Keep hammer++ to replay the search."

/-- Expose a single structural refinement. Reuse the planner's ranking of
    induction variables and its eliminators, without guessing new premises. -/
private def step (ref : Syntax) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  if target.isForall then
    let (_, child) ← g.intro1P
    setGoals [child]
    return
  if target.isAppOf ``And || target.isAppOf ``Iff then
    evalTactic (← `(tactic| constructor))
    return
  if (← observing? (evalTactic (← `(tactic| first | assumption | rfl | simp)))).isSome then
    return
  for (d, recursor) in ← InductiveCore.inductionChoices g do
    let snapshot ← Tactic.saveState
    try
      let children ← InductiveCore.split g d recursor false
      setGoals children
      return
    catch _ => snapshot.restore
  close ref false

private def invoke (ref : Syntax) (single suggestion : Bool) : TacticM Unit := do
  let initial ← Tactic.saveState
  try
    focus <| Term.withoutErrToSorry <| withoutRecover do
      withMainContext do
        unless ← isProp (← getMainTarget) do
          throwError "hammer++ expects a proposition"
        if single then step ref else close ref suggestion
  catch ex =>
    initial.restore
    throw ex

/-- Solve the focused goal using the Stage 9 planner. -/
elab &"hammer" noWs "++" : tactic => do invoke (← getRef) false false

/-- Solve the focused goal and offer a checked replacement in the Infoview. -/
elab &"hammer" noWs "++?" : tactic => do invoke (← getRef) false true

/-- Introduce, split, simplify or perform a single induction on the focused goal. -/
elab &"hammer" noWs "++" noWs &"_step" : tactic => do invoke (← getRef) true false

end LeanHammerPlusPlus.Interactive
