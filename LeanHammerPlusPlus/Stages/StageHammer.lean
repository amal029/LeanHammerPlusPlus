import LeanHammerPlusPlus.Stages.StagePlanner
import LeanHammerPlusPlus.Cooperative

open Lean Meta Elab Tactic
namespace LeanHammerPlusPlus.Stages

/-- Stock LeanHammer, with the original branch isolation and checked exchange.
Only a graph-selected closed node with an unsuccessful domain pass is eligible.
The first successful branch commits its proof to Lean. -/
private def nodeHammer (start : Nat) (count : IO.Ref Nat) : Backend :=
    fun s id root rules => do
  let now ← IO.monoMsNow
  if (← count.get) >= 3 || now+2200 > start+114500 then return false
  count.modify (·+1)
  let stopAt := min (start+114500) (now+4000)
  let targets ← getGoals
  let saved ← Tactic.saveState
  let t ← root.getType
  let mut success := false
  let mut note := ""
  s.log "stockBegin" [("id",toJson id),("rules",toJson rules.size)]
  try
    let h := (← mkFreshExprMVarAt {} {} t .syntheticOpaque).mvarId!
    setGoals [h]
    Cooperative.tryObligation start id stopAt h rules
    let value ← instantiateMVars (mkMVar h)
    if value.hasMVar || value.hasFVar || value.hasSorry then throwError "open node"
    checkWithKernel value
    unless ← isDefEq (← inferType value) t do throwError "wrong node type"
    let n ← mkAuxDeclName (Name.mkSimple s!"lhHelperHammer_{id}")
    let params := ((Lean.collectLevelParams {} t).collect value).params.toList
    addDecl (.thmDecl {name:=n,levelParams:=params,type:=t,value})
    for ax in ← collectAxioms n do
      unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
    root.assign (mkConst n (params.map Level.param))
    AlgITP.archiveHelper n
    success := true
  catch ex =>
    note := ((← ex.toMessageData.toString).take 200).toString
  if success then setGoals targets else saved.restore
  s.log "stockEnd" [("id",toJson id),("proved",toJson success),("elapsed",toJson ((← IO.monoMsNow)-now)),("detail",toJson note)]
  return success

/-- Optional external cooperation is enabled by importing Hammer in the client. -/
def cooperate (stock : Bool) (stop : Nat) : TacticM Unit := do
  let start ← IO.monoMsNow
  let count ← IO.mkRef 0
  let allowNested := stock && (← IO.getEnv "HAMMERPP_NESTED_HAMMER") == some "1"
  let backend := if allowNested then some (nodeHammer start count) else none
  try
    Cooperative.run (run backend) stock stop
  finally
    -- Never allow a later invocation to read this goal's graph or mailbox.
    modifyEnv fun env =>
      let env := ProofGraph.ext.setState env none
      let env := ProofGraph.Global.specialistExt.setState env none
      let env := ProofGraph.cutMailboxExt.setState env none
      let env := ProofGraph.lookupExt.setState env none
      Memory.ext.setState env none

end LeanHammerPlusPlus.Stages
