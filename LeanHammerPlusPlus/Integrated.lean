import LeanHammerPlusPlus.Stock
import LeanHammerPlusPlus.AlgITP
import Lean.Elab.Parallel

open Lean Meta Elab Tactic

namespace LeanHammerPlusPlus.Integrated

private def plannerOnly (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  return (`LeanHammerPlusPlus).isPrefixOf env.header.moduleNames[i.toNat]!

def event (start : Nat) (branch status : String) (detail := "") : IO Unit := do
  let some path ← IO.getEnv "HAMMERPP_BRANCHES" | return
  let value := Json.mkObj [("branch", toJson branch), ("status", toJson status),
    ("elapsed_ms", toJson ((← IO.monoMsNow) - start)), ("detail", toJson detail)]
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn value.compress
  h.flush

-- Follow locally generated constants too, since Hammer may close the goal
-- by referring to its own auxiliary declaration rather than directly.
def checkBoundary (proof : Expr) (approved : Array Name := #[]) : MetaM Unit := do
  let env ← getEnv
  let mut todo := proof.getUsedConstants
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if approved.contains n then continue
    if plannerOnly env n then throwError "planner-only premise in Hammer proof: {n}"
    if (env.getModuleIdxFor? n).isNone then
      if let some c := env.find? n then
        todo := todo ++ c.type.getUsedConstants
        if let some v := c.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants

def branch (start : Nat) (label : String) (action : TacticM Unit) : TacticM String := do
  event start label "started"
  let original ← getGoals
  try
    action
    pruneSolvedGoals
    unless (← getGoals).isEmpty do throwError "unfinished goals"
    for g in original do
      let proof ← instantiateMVars (mkMVar g)
      if proof.hasMVar || proof.hasSorry then throwError "incomplete proof"
      if label == "stock" then checkBoundary proof
    event start label "complete"
    return label
  catch ex =>
    event start label "failed" ((← ex.toMessageData.toString).take 800).toString
    throw ex

end LeanHammerPlusPlus.Integrated
