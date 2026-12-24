import LeanHammerPlusPlus.Stages.Logic
import LeanHammerPlusPlus.AlgITP
import LeanHammerPlusPlus.Stages.InvariantLab
import LeanHammerPlusPlus.Stages.Archive
import LeanHammerPlusPlus.Memory

open Lean Meta Elab Tactic
namespace LeanHammerPlusPlus.Stages
open ProofGraph

abbrev Backend := Store → Nat → MVarId → Array Name → TacticM Bool

initialize registerTraceClass `hammerPlusPlus

private def search (route : String) : TacticM Unit := do
  if route == "algebra" then AlgITP.runAlgebra
  else if route == "logic" then Logic.runHard
  else AlgITP.runDatatype

private def specialize (route : String) (hammer : Option Backend)
    (s : Store) (id : Nat) (root : MVarId) (names : Array Name) (untilMs : Nat) :
    TacticM Unit := do
  let previous ← getGoals
  let n := (← s.state.get).nodes[id]!
  let slot := (← mkFreshExprMVarAt {} {} n.type .syntheticOpaque).mvarId!
  -- The graph stores closed telescopes, whereas the domain entry points see
  -- the binders introduced by a theorem declaration.
  let (_,g) ← slot.intros
  setGoals [g]
  let start ← IO.monoMsNow
  let ok ← tryCatchRuntimeEx (do
    g.withContext do
      let hit ← if s.stage >= 7 && route == "datatype" then AlgITP.Invariants.tryInvariant g else pure false
      if !hit && (← IO.monoMsNow) < untilMs then search route
      let val ← instantiateMVars (mkMVar slot)
      if val.hasMVar || val.hasFVar || val.hasSorry then return false
      checkWithKernel val
      unless ← isDefEq (← inferType val) n.type do return false
      root.assign val
      return true) (fun e => do
        s.log "specialistOpen" [("id",toJson id),("reason",toJson ((← e.toMessageData.toString).take 190).toString)]
        return false)
  s.log "domainSearch" [("id",toJson id),("route",toJson route),("proved",toJson ok),
     ("elapsed",toJson ((← IO.monoMsNow)-start))]
  setGoals previous
  if ok || (← s.state.get).nodes[id]!.proof.isSome then return
  if let some backend := hammer then
    if ← backend s id root names then s.log "stockNode" [("id",toJson id)]

def run (hammer : Option Backend := none) : TacticM Unit := withMainContext do
  let roots ← getGoals
  let root ← getMainGoal
  let route ← forallTelescopeReducing (← root.getType) fun _ t => do
    let profile ← AlgITP.Tower.discover
    if !t.isAppOf ``Eq then return "logic"
    if !(AlgITP.Tower.enabled profile `reassociate).isEmpty then return "algebra"
    if t.getAppArgs[0]!.isAppOf ``Quotient then return "logic"
    return "datatype"
  beginTrace roots
  let some s := ext.getState (← getEnv) | throwError "missing graph"
  s.log "controlStart" [("stage",toJson s.stage), ("domain",toJson route)]
  modifyEnv fun e => Global.specialistExt.setState e (some (specialize route hammer))
  let initial ← getMCtx
  try
    let root ← getMainGoal
    let fromMemory ← Memory.setup root
    let reused ← if !fromMemory && s.stage == 9 then fromArchive route root else pure fromMemory
    let hit ← if reused then pure true else if s.stage >= 7 && route == "datatype" then AlgITP.Invariants.tryInvariant root else pure false
    if hit then
      setGoals []
      solved root (if reused then "archive" else "invariant")
    else
      search route
      for g in roots do solved g "planner"
  catch ex =>
    let atFailure ← getMCtx
    setMCtx initial
    if roots.length == 1 && ((← Global.pulse roots.head! "last") ||
          (← useReady roots.head! "root.recovery")) then
      setGoals []
    else
      setMCtx atFailure
      throw ex
  finally
    Global.finish
    report
  pruneSolvedGoals
  unless (← getGoals).isEmpty do throwError "Stage 9 left open obligations"
  for goal in roots do
    let proof ← instantiateMVars (mkMVar goal)
    if proof.hasMVar || proof.hasSorry then throwError "incomplete proof"
  trace[hammerPlusPlus] "Stage 9 closed the goal via {route}"

end LeanHammerPlusPlus.Stages
