import Lean
open Lean Meta Elab Tactic
namespace LeanHammerPlusPlus

register_option hammerPlusPlus.externalPremises : Bool := {
  defValue := false
  descr := "Allow optional Hammer to call its configured premise selector (may start a service)."
}

/-- Use the imported upstream tactic. Its speculative diagnostics are kept as
warnings only if it actually returns complete proof terms for the input goals. -/
def runStock (seconds : Nat) (hints : Array (TSyntax `term) := #[]) : TacticM Unit := do
  let goals ← getGoals
  let oldMessages ← Core.getMessageLog
  Core.resetMessageLog
  let args := if hints.isEmpty then "" else
    " [" ++ String.intercalate ", " (hints.toList.map fun stx => stx.raw.getId.toString) ++ "]"
  -- Zero library quotas keep Hammer local. Explicit graph hypotheses are
  -- still passed to the solver and do not need a premise-selection service.
  let premises := if hammerPlusPlus.externalPremises.get (← getOptions) then "" else
    ", duperPremisesShort := 0, duperPremisesLong := 0, aesopPremises := 0, grindPremises := 0, smtPremises := 0"
  let config := " {wallclockTimeout := " ++ toString seconds ++
    ", solverLongTimeout := " ++ toString (min 24 seconds) ++ premises ++ "}"
  try
    let .ok parsed := Parser.runParserCategory (← getEnv) `tactic ("hammer" ++ args ++ config)
      | throwError "the optional Hammer tactic is unavailable"
    evalTactic parsed
    pruneSolvedGoals
    unless (← getGoals).isEmpty do throwError "hammer left goals"
    for goal in goals do
      let some proof ← getExprMVarAssignment? goal | throwError "hammer did not assign the goal"
      let proof ← instantiateMVars proof
      if proof.hasMVar || proof.hasSorry then throwError "hammer returned an incomplete proof"
      let env ← getEnv
      if proof.getUsedConstants.any (fun n => (env.find? n).any ConstantInfo.isUnsafe) then
        throwError "hammer returned a proof containing an unsafe premise"
    let log ← Core.getMessageLog
    Core.setMessageLog (oldMessages ++ log.errorsToWarnings)
  catch ex =>
    Core.setMessageLog (oldMessages ++ (← Core.getMessageLog))
    throw ex

end LeanHammerPlusPlus
