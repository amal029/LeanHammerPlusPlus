import LeanHammerPlusPlus.Cuts
import LeanHammerPlusPlus.AlgITP.Hypothetical
open Lean Meta Elab Tactic
namespace LeanHammerPlusPlus.ProofGraph.Global

/-- A dependency selected by the graph is always a closed proposition. Run
the domain strategy outside the heuristic probes so that its checked declarations
stay in scope. A nested proof shares the graph and has no new outer deadline. -/
abbrev Specialist := Store → Nat → MVarId → Array Name → Nat → TacticM Unit
initialize specialistExt : EnvExtension (Option Specialist) ←
  registerEnvExtension (pure none) (asyncMode := .local)
def deadline (outer : Nat) : MetaM Nat := do
  let some s := ext.getState (← getEnv) | return outer
  let c ← s.control.get
  return min (← searchStop (s.clock+116000)) (if c.innerDeadline == 0 then outer else min outer c.innerDeadline)

private def dispatch (s : Store) (names : Array Name) : TacticM Unit := do
  let some act := specialistExt.getState (← getEnv) | return
  let c ← s.control.get
  let st ← s.state.get
  if c.busy || c.specialistCalls >= 7 || c.specialistMs >= 19000 ||
     st.nodes.isEmpty || st.nodes[0]!.proof.isSome then return
  let remaining := c.specialistQueue.filter fun i =>
    i != 0 && !c.banned.contains i && !c.forwarded.contains i && st.nodes[i]!.proof.isNone
  if remaining.isEmpty then return
  let id := (c.ranking.find? remaining.contains).getD remaining[0]!
  let begin ← IO.monoMsNow
  let stopAt := min (← searchStop (s.clock+114000)) (begin + min 3200 (19000-c.specialistMs))
  if stopAt < begin+300 then return
  let previous ← getGoals
  let messages ← Core.getMessageLog
  let t := st.nodes[id]!.type
  if t.hasMVar || t.hasFVar || t.hasSorry then return
  s.control.modify fun v => {v with busy:=true, innerDeadline:=stopAt, forwarded:=v.forwarded.insert id, specialistCalls:=v.specialistCalls+1}
  s.log "specialistStart" [("id",toJson id),("quota",toJson (stopAt-begin)),("available",toJson names.size)]
  let mut reason := ""
  try
    let root := (← mkFreshExprMVarAt {} {} t .syntheticOpaque).mvarId!
    setGoals [root]
    act s id root names stopAt
    if ← root.isAssigned then
      let p ← instantiateMVars (mkMVar root)
      unless p.hasMVar || p.hasFVar || p.hasSorry do
        checkWithKernel p
        if ← isDefEq (← inferType p) t then mark s id p "specialist"
  catch ex =>
    reason := ((← ex.toMessageData.toString).take 250).toString
  finally
    setGoals previous
    Core.setMessageLog messages
    let elapsed := (← IO.monoMsNow) - begin
    s.control.modify fun v => {v with busy:=false,innerDeadline:=0,specialistMs:=v.specialistMs+elapsed}
    s.log "specialistEnd" [("id",toJson id),("elapsed",toJson elapsed),
      ("proved",toJson (← s.state.get).nodes[id]!.proof.isSome),("detail",toJson reason)]

private def closeOne (g : MVarId) (names : Array Name) (deep : Bool) : TacticM Unit := do
  let (_,body) ← g.intros
  body.withContext do
    let rules ← AlgITP.Hypothetical.rulesFor names
    let mut rs := rules
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) then
        try rs ← rs.add (.fvar d.fvarId) #[] d.toExpr catch _ => pure ()
    let ctx ← Simp.mkContext {maxSteps := 240} #[rs] (← getSimpCongrTheorems)
    let p ← Tactic.saveState
    try
      let (res,_) ← simpTarget body ctx
      if res.isNone then return
      if let some child := res then
        child.refl
        return
    catch _ => pure ()
    p.restore
    setGoals [body]
    if deep then
      evalTactic (← `(tactic| first | assumption | rfl | (simp_all; done) | solve_by_elim (maxDepth := 4) | grind))
    else
      evalTactic (← `(tactic| first | assumption | rfl | (simp_all; done) | solve_by_elim (maxDepth := 3)))
    pruneSolvedGoals
    unless (← getGoals).isEmpty do throwError "residual"

private def attack (s : Store) (id pass : Nat) (names : Array Name) : TacticM Bool := do
  let st ← s.state.get
  let t := st.nodes[id]!.type
  let error ← scratch (do
    let root := (← mkFreshExprMVarAt {} {} t .syntheticOpaque).mvarId!
    setGoals [root]
    let snap ← Tactic.saveState
    let closed ← try
      closeOne root names (pass > 0)
      pure true
    catch _ =>
      snap.restore
      pure false
    if !closed then
      let (_,body) ← root.intros
      let splits ← InductiveCore.inductionChoices body
      if splits.isEmpty then
        if pass == 0 then closeOne body names true
        else InductiveCore.rewriteClosure body names 64
      else
        let (v,ind) := splits[pass % splits.size]!
        let children ← try InductiveCore.split body v ind (pass == 0 || pass >= splits.size)
                       catch _ => InductiveCore.split body v ind false
        refinement root children "schedule.split"
        for child in children do
          let ok ← try
            closeOne child names (pass > 0)
            pure true
          catch _ => pure false
          if ok then solved child "schedule.case"
          else
            blocked child 1
            if s.stage >= 5 then
              observe "case" fun store => do
                let c ← store.generalize child "open case"
                store.log "candidate" [("id",toJson c.id),("item",toJson (0:Nat)),("origin",toJson "cut.case")]
    let p ← instantiateMVars (mkMVar root)
    unless p.hasMVar || p.hasSorry do mark s id p "schedule") (if pass == 0 then 10000 else 18500)
  let proved := (← s.state.get).nodes[id]!.proof.isSome
  s.log "attempted" [("id",toJson id),("pass",toJson pass),("proved",toJson proved),("limit",toJson error)]
  return proved

private partial def pursue (s : Store) (id : Nat) (anc : List Nat) (stop : Nat)
    (names : Array Name) : TacticM Unit := do
  if anc.contains id || anc.length > 3 || (← IO.monoMsNow) >= stop then return
  let c ← s.control.get
  let st ← s.state.get
  if st.nodes[id]!.proof.isSome || c.banned.contains id || c.picks >= 40 then return
  let (pass,old) := c.attempts.getD id (0,0)
  if pass >= 3 || (pass >= 2 && old >= st.serial) then return
  s.control.modify fun a => {a with attempts := a.attempts.insert id (pass+1,st.serial),picks:=a.picks+1}
  let why := if pass == 0 then "new" else if st.serial > old then "facts" else "different split or deeper closure"
  s.log "schedule" [("id",toJson id),("ancestors",toJson anc),("reason",toJson why),
    ("pass",toJson pass),("facts",toJson st.serial)]
  if ← attack s id pass names then return
  if s.stage >= 6 then
    s.control.modify fun v => {v with specialistQueue:=v.specialistQueue.push id}
  if (← IO.monoMsNow) >= stop then return
  if s.stage >= 5 then generate s id
  if (← s.state.get).nodes[id]!.proof.isSome then return
  let r ← analyze s id anc "prerequisite"
  let valid := r.sets.flatten.eraseDups
  let must := if r.complete then required r.sets else []
  let ranked := (must ++ valid).eraseDups
  for child in ranked.take 2 do
    if (← s.state.get).nodes[id]!.proof.isSome then break
    pursue s child (id :: anc) stop names

private def controller (s : Store) (site : String) (names : Array Name) : TacticM Unit := do
  let before ← s.control.get
  let st ← s.state.get
  if st.nodes.isEmpty || st.nodes[0]!.proof.isSome || before.spent >= 8500 || before.samples >= 110 then return
  let start ← IO.monoMsNow
  let stop := min (← searchStop (s.clock+114500)) (start+min 900 (8500-before.spent))
  if start >= stop then return
  if s.stage >= 5 then generate s 0
  let r ← analyze s 0 [] site
  if s.stage >= 4 then
    let c ← s.control.get
    let fresh := c.ranking.filter fun i => !c.attempts.contains i
    let earlier := c.ranking.filter fun i => c.attempts.contains i
    let must := if r.complete then required r.sets else []
    let todo := (must ++ fresh.toList ++ earlier.toList).eraseDups
    let mut taken := 0
    for i in todo do
      if (← IO.monoMsNow) >= stop || taken >= 3 || (← s.state.get).nodes[0]!.proof.isSome then break
      let n := (← s.control.get).picks
      pursue s i [0] stop names
      if (← s.control.get).picks > n then taken := taken + 1
    -- Reserve a turn for an unresolved child even when no route is complete.
    if s.stage >= 5 && (← IO.monoMsNow) < stop && !(← s.state.get).nodes[0]!.proof.isSome then
      let current ← s.state.get
      let view := slice current 0
      let ctl ← s.control.get
      if let some i := view.nodes.find? (fun i => i != 0 && current.nodes[i]!.proof.isNone &&
          !ctl.expanded.contains i && !ctl.banned.contains i && current.nodes[i]!.alternatives.isEmpty) then
        generate s i
    if (← s.state.get).plans.size != st.plans.size || (← s.state.get).serial != st.serial then
      discard <| analyze s 0 [] "after"
  let elapsed := (← IO.monoMsNow)-start
  s.control.modify fun a => {a with spent:=a.spent+elapsed}
  s.log "turn" [("site",toJson site),("elapsed",toJson elapsed)]

/-- The ordinary planner retains slots between controller turns. Never commit
    scratch goals, conjectures, new environment entries or tactic failures. -/
def pulse (g : MVarId) (site : String) (names : Array Name := #[]) (every := 1) : TacticM Bool := do
  let some s := ext.getState (← getEnv) | return false
  if ← g.isAssigned then return false
  let c ← s.control.get
  if c.busy then return false
  s.control.modify fun x => {x with ticks:=x.ticks+1}
  if c.ticks % every == 0 && c.spent < 8500 && c.samples < 110 then
    if let some why ← scratch (controller s site names) 85000 then
      s.log "turnLimit" [("site",toJson site),("detail",toJson why)]
      s.control.modify fun a => {a with spent:=a.spent+900}
  if s.stage >= 6 then dispatch s names
  if s.stage < 4 then return false
  return ← useReady g ("schedule." ++ site)

def finish : MetaM Unit := observe "final" fun s => do
  if !(← s.state.get).nodes.isEmpty then
    discard <| analyze s 0 [] "final"
    let c ← s.control.get
    s.log "controlEnd" [("stage",toJson s.stage),("picks",toJson c.picks),("spent",toJson c.spent),("samples",toJson c.samples)]

/-- Reorder existing reserved requests without disturbing certified discharges.
    Even an unmatched ordinary proposal retains exploration slots. -/
def priorities : MetaM (Array Expr) := do
  let some s := ext.getState (← getEnv) | return #[]
  if s.stage < 4 || (← s.control.get).busy then return #[]
  let st ← s.state.get
  return (← s.control.get).ranking.filterMap fun i =>
    if st.nodes[i]!.proof.isNone then some st.nodes[i]!.type else none
end LeanHammerPlusPlus.ProofGraph.Global
