import LeanHammerPlusPlus.Fronts
import LeanHammerPlusPlus.InductiveCore

open Lean Meta Elab Tactic
namespace LeanHammerPlusPlus.ProofGraph.Global

def scratch (action : TacticM Unit) (budget := 6000) : TacticM (Option String) := do
  let point ← Tactic.saveState
  let now ← IO.getNumHeartbeats
  let reason ← tryCatchRuntimeEx (do
    withTheReader Core.Context (fun c => {c with initHeartbeats := now, maxHeartbeats := budget*1000}) action
    pure none) (fun ex => do pure <| some ((← ex.toMessageData.toString).take 160).toString)
  point.restore
  return reason

private def residual (s : Store) (root : MVarId) (why : String) (f : TacticM (List MVarId)) :
    TacticM Unit := do
  let before := (← s.state.get).plans.size
  let error ← scratch (do
    let pending ← f
    if pending.isEmpty then
      solved root ("cut." ++ why)
      return
    for child in pending do
      let goalType ← instantiateMVars (← child.getType)
      if goalType.hasMVar || !(← child.withContext <| isProp goalType) then
        throwError "dependent obligation is unresolved"
    s.capture root pending ("cut." ++ why)
    let st ← s.state.get
    if st.plans.size == before then return
    let e := st.plans[before]!
    for i in e.children do
      s.log "candidate" [("id",toJson i),("item",toJson (0:Nat)),("origin",toJson ("cut." ++ why))]
    s.log "cut" [("parent",toJson e.parent),("kind",toJson why),("edge",toJson before),
      ("children",toJson e.children)]) 2400
  if let some detail := error then
    s.log "cutRejected" [("kind",toJson why),("detail",toJson detail)]

private partial def sizeOfTerm (t : Expr) : Nat :=
  t.getAppArgs.foldl (fun n a => n + sizeOfTerm a) 1

private partial def occurrences (sub t : Expr) : Nat :=
  if sub == t then 1 else t.getAppArgs.foldl (fun n a => n + occurrences sub a) 0

/-- Reward compression only for a proper subexpression repeated across the
    equation. Variables constrained by hypotheses are not counted as removed.
    A sharing pattern that still refers to a removed variable would admit an
    independent value in its place. Such cuts get no structural priority. -/
def compression (t sub fresh : Expr) (support : Array Expr) : MetaM (Nat × Nat × Nat) := do
  unless t.isAppOfArity ``Eq 3 do return (0,0,0)
  let l := t.appFn!.appArg!
  let r := t.appArg!
  let copies := occurrences sub l + occurrences sub r
  let gain := sizeOfTerm t - sizeOfTerm fresh
  if copies < 2 || sub == l || sub == r || occurrences sub l == 0 ||
      occurrences sub r == 0 || gain == 0 then return (0,copies,gain)
  let constrained ← support.mapM inferType
  let mut removed := 0
  for f in (Lean.collectFVars {} sub).fvarSet.toArray do
    if constrained.any (fun a => a.containsFVar f) then continue
    if fresh.containsFVar f then return (0,copies,gain)
    removed := removed + 1
  if removed < 2 then return (0,copies,gain)
  return (1000 * (removed-1) + min 999 gain, copies, gain)

/-- Replace every occurrence of a repeated subterm. Generalization precedes
    any attempt. Check that its specialization reconstructs the exact sequent. -/
private def abstractSite (s : Store) (parent : Nat) (args : Array Expr) (t term : Expr) :
    MetaM Unit := do
  let st ← s.state.get
  let ty ← inferType term
  if (← isProp ty) || (← whnf ty).isForall || ty.isSort then return
  withLocalDeclD `abstracted ty fun x => do
    let fresh := t.replace fun e => if e == term then some x else none
    if fresh == t then return
    check fresh
    let support ← args.filterM fun a => do isProp (← inferType a)
    let schema ← abstractGap fresh support
    if ← equivalent st.nodes[parent]!.type schema.type then return
    let id ← s.intern schema.type "abstracted"
    let recipe ← withLocalDeclD `use schema.type fun h => do
      let applied := (← schema.instantiate h fresh).replaceFVar x term
      unless ← isDefEq (← inferType applied) t do throwError "specialization mismatch"
      let body ← mkLambdaFVars args applied
      mkLambdaFVars #[h] body
    s.log "candidate" [("id",toJson id),("item",toJson (0:Nat)),("origin",toJson "cut.abstract")]
    s.connect parent #[id] recipe "cut.abstract"
    if (← s.state.get).plans.size > st.plans.size then
      if s.stage == 9 && parent == 0 then
        let (score, copies, gain) ← compression t term fresh support
        s.log "compression" [("id",toJson id),("score",toJson score),
          ("occurrences",toJson copies),("saved",toJson gain),("term",toJson (← ppExpr term).pretty)]
        if score > 0 then
          s.control.modify fun c => {c with structural := c.structural.insert id score}
          if let some channel := cutMailboxExt.getState (← getEnv) then
            let req : CutRequest := ⟨id,st.plans.size,score,schema.type,st.nodes[parent]!.type,recipe⟩
            channel.atomically do
              let prior ← get
              if (prior.map (·.priority) |>.getD 0) < score then set (some req)
      s.log "cut" [("parent",toJson parent),("kind",toJson "abstract"),("edge",toJson st.plans.size),
        ("children",toJson #[id])]

private partial def terms (t : Expr) (acc : Array Expr := #[]) (fuel := 6) : Array Expr := Id.run do
  if fuel == 0 || acc.size >= 32 || acc.contains t || t.hasLooseBVars then return acc
  let mut out := if t.isApp || t.isFVar then acc.push t else acc
  for a in t.getAppArgs do out := terms a out (fuel-1)
  return out

private def eqCuts (s : Store) (root g : MVarId) (l r : Expr) : TacticM Unit := do
  let ty ← inferType l
  let mut mids : Array Expr := #[]
  -- Move an outer observer across nested applications on either side.
  for side in #[l,r] do
    if !side.isApp then continue
    let inner := side.appArg!
    for sub in inner.getAppArgs do
      if sub.isSort then continue
      let v := mkApp side.appFn! sub
      if v != l && v != r && !mids.contains v then mids := mids.push v
  for a in terms l ++ terms r do
    if a != l && a != r && !mids.contains a then mids := mids.push a
  let mut kept := 0
  for mid in mids.extract 0 24 do
    if kept >= 3 then break
    let good ← try
      check mid
      pure <| (← isDefEq ty (← inferType mid)) && !(← isDefEq mid l) && !(← isDefEq mid r)
    catch _ => pure false
    unless good do continue
    residual s root "transitivity" do
      let a ← mkFreshExprSyntheticOpaqueMVar (← mkEq l mid)
      let b ← mkFreshExprSyntheticOpaqueMVar (← mkEq mid r)
      g.assign (← mkEqTrans a b)
      return [a.mvarId!,b.mvarId!]
    kept := kept + 1

/-- One common procedure for all suites, driven by the sequent. Each attempt
    is rolled back. Only independently checked closed implications survive. -/
def generate (s : Store) (id : Nat) : TacticM Unit := do
  let c ← s.control.get
  if c.expanded.contains id || c.expanded.size >= 22 then return
  s.control.modify fun old => {old with expanded := old.expanded.insert id}
  let st ← s.state.get
  let start ← IO.monoMsNow
  let error ← scratch (do
    let root := (← mkFreshExprMVarAt {} {} st.nodes[id]!.type .syntheticOpaque).mvarId!
    let (xs,g) ← root.intros
    g.withContext do
      let args := xs.map mkFVar
      let t ← instantiateMVars (← g.getType)
      let ts := terms t
      let hyps ← args.filterM fun a => do isProp (← inferType a)
      if t.isAppOfArity ``And 2 || t.isAppOfArity ``Iff 2 then
        residual s root "components" do
          setGoals [g]
          evalTactic (← `(tactic| constructor))
          getGoals
      if t.isAppOfArity ``Exists 2 then
        let ty := t.appFn!.appArg!
        let pred := t.appArg!
        let mut seen := 0
        let premises ← hyps.mapM fun h => do inferType h
        let mut ws := args ++ premises.flatMap (fun h => terms h)
        for app in args do
          let fnTy ← whnf (← inferType app)
          if !fnTy.isForall then continue
          for arg in args.extract 0 8 do
            if ws.size >= 48 then break
            if ← isDefEq fnTy.bindingDomain! (← inferType arg) then ws := ws.push (mkApp app arg)
        for w in ws do
          if seen >= 4 then break
          if ← isDefEq (← inferType w) ty then
            residual s root "witness" do
              let proof ← mkFreshExprSyntheticOpaqueMVar (mkApp pred w)
              g.assign (← mkAppOptM ``Exists.intro #[some ty,some pred,some w,some proof])
              return [proof.mvarId!]
            seen := seen + 1
      let mut uses := 0
      for h in hyps.reverse.extract 0 8 do
        let prop ← inferType h
        if prop.isForall then
          residual s root "premise" (g.apply h)
        if prop.isAppOfArity ``Eq 3 || prop.isAppOfArity ``Iff 2 || prop.isForall then
          for rev in #[false,true] do
            if uses >= 6 then break
            uses := uses+1
            residual s root (if rev then "rewrite.backward" else "rewrite.forward") do
              let step ← g.rewrite t h rev
              if step.eNew == t then throwError "unchanged"
              let child ← g.replaceTargetEq step.eNew step.eqProof
              return child :: step.mvarIds
      let mut generated := 0
      for sub in ts.extract 1 15 do
        if generated >= 3 then break
        if !sub.isApp || sub == t || !sub.hasFVar then continue
        let n := (← s.state.get).plans.size
        try abstractSite s id args t sub catch _ => pure ()
        if (← s.state.get).plans.size > n then generated := generated+1
      if t.isAppOfArity ``Eq 3 then eqCuts s root g t.appFn!.appArg! t.appArg!
      let choices ← InductiveCore.inductionChoices g
      for (major,recursive) in choices.extract 0 2 do
        residual s root (if recursive then "induction" else "cases") do
          InductiveCore.split g major recursive recursive) 16000
  s.log "expansion" [("id",toJson id),("elapsed",toJson ((← IO.monoMsNow)-start)),
    ("added",toJson ((← s.state.get).plans.size-st.plans.size)),("error",toJson error)]
end LeanHammerPlusPlus.ProofGraph.Global
