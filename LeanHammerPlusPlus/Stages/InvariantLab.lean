import LeanHammerPlusPlus.AlgITP.Datatype
import Lean.Util.CollectAxioms

/- First-order datatype laboratory. All conjectures and plans are built from
   reachable equations. Sampling only proposes laws. Lean checks every proof. -/
open Lean Meta Elab Tactic
namespace LeanHammerPlusPlus.AlgITP.Invariants
set_option maxHeartbeats 3000000

private def event (phase status : String) (gap detail : String := "") : TacticM Unit := do
  logSearchEvent <| Json.mkObj [("phase",toJson phase),("status",toJson status),
    ("gap",toJson gap),("detail",toJson detail),("ms",toJson (← IO.monoMsNow))]

private structure Op where
  n : Name
  inputs : List Name
  out : Name
  eqs : Array Name
  recur : Bool
  proj : Bool
  deriving Inhabited
private def Op.f (o : Op) := o.n.toString
private structure Model where
  ops : List Op
  defs : List String
  num : Name
  z : String
  s : String
  bit : Name
  yes : String
  no : String
  dataTy : Name
  left : Expr
  right : Expr
  x : Expr
  start : Nat
  facts : IO.Ref (List (String × String))
  flow : Flow.Model
  algebra : IO.Ref Tower.Profile

private def ctors (n : Name) : MetaM (List Name) := do
  let some (.inductInfo i) := (← getEnv).find? n | return []
  return i.ctors
private def spine (n : Name) : MetaM (List Name × Name) := do
  forallTelescope (← getConstInfo n).type fun xs b => do
    return (← xs.toList.mapM fun x => do return (← inferType x).getAppFn.constName!.eraseMacroScopes,
      b.getAppFn.constName!)
private def shape (g : MVarId) (flow : Flow.Model) : TacticM Model := do
  let start ← IO.monoMsNow
  let t ← g.getType
  let some (_,l,r) := t.eq? | throwError "expected equality"
  let x := l.appArg!
  let arg := (← inferType x).constName!
  let eqs := flow.equations
  let mut ns := #[]
  let mut ops := []
  for eq in eqs do
    let n ← forallTelescope (← getConstInfo eq).type fun _ e => do
      let some (_,a,_) := e.eq? | throwError "no equation"
      return a.getAppFn.constName!
    if ns.contains n then continue
    ns := ns.push n
    let some rules ← getEqnsFor? n | continue
    let (inputs,out) ← spine n
    let mut recur := false
    let mut proj := false
    for rule in rules do
      let (rr,pp) ← forallTelescope (← getConstInfo rule).type fun _ e => do
        let some (_,a,b) := e.eq? | return (false,false)
        return (b.getUsedConstants.contains n,inputs.length == 1 && a.appArg!.isApp && b.isFVar)
      recur := recur || rr
      proj := proj || pp
    ops := ops ++ [Op.mk n inputs out rules recur proj]
  let mut num := Name.anonymous
  let mut bit := Name.anonymous
  let mut z := ""
  let mut s := ""
  let mut y := ""
  let mut b := ""
  for k in (ops.flatMap fun op => op.out :: op.inputs).eraseDups do
    let [u,v] ← ctors k | continue
    if (← spine u).1 != [] then continue
    if (← spine v).1 == [k] then
      num := k
      z := u.toString
      s := v.toString
    if (← spine v).1 == [] then
      bit := k
      y := u.toString
      b := v.toString
  let defs := ops.map (·.f)
  event "input" "signature" (← ppExpr t).pretty s!"{ops.length} operations, {eqs.size} equations, {num}, {bit}, input {arg}"
  return ⟨ops,defs,num,z,s,bit,y,b,arg,l,r,x,start,← IO.mkRef [],flow,← IO.mkRef #[]⟩

private def facts (m : Model) (tags : List String) : TacticM (List String) := do
  return (← m.facts.get).filterMap fun (key,n) => if tags.contains key then some n else none
private def names (xs : List String) := String.intercalate ", " xs.eraseDups
/-- Simplify equalities directly, with no propositional rewriting by iff. -/
elab "inv_reduce" "[" keys:ident,* "]" : tactic => withMainContext do
  let mut rules : SimpTheorems := {}
  for k in keys.getElems do
    let n := k.getId
    if let some es ← getEqnsFor? n then
      for e in es do rules ← rules.addConst e
    else rules ← rules.addConst n
  let ctx ← Simp.mkContext {maxSteps := 2400, failIfUnchanged := false} #[rules] (← getSimpCongrTheorems)
  let (some sub,_) ← simpAll (← getMainGoal) ctx | replaceMainGoal []
  try sub.refl; replaceMainGoal [] catch _ => replaceMainGoal [sub]


private def sm (xs : List String) := "inv_reduce [" ++ names (xs.filter (· != "*")) ++ "]"
private def app (f x : String) := "(" ++ f ++ " " ++ x ++ ")"
private def op2 (f x y : String) := "(" ++ f ++ " " ++ x ++ " " ++ y ++ ")"
private def allN (n : Name) (args body : String) := s!"∀ ({args} : {n}), {body}"
private def runPlan (m : Model) (target : MVarId) (plan : String) : TacticM Bool := do
  if (← IO.monoMsNow) > (← ProofGraph.Global.deadline (m.start + 15000)) then return false
  let sn ← Tactic.saveState
  let wall ← IO.monoMsNow
  let start ← IO.getNumHeartbeats
  let ok ← tryCatchRuntimeEx (do
    let .ok code := Parser.runParserCategory (← getEnv) `tactic ("(" ++ plan ++ "\n)") | throwError "plan syntax rejected"
    setGoals [target]
    withTheReader Core.Context (fun ctx => {ctx with initHeartbeats := start, maxHeartbeats := 65000000}) do
      withoutRecover <| evalTactic code
    pruneSolvedGoals
    if (← getGoals).isEmpty && (← target.isAssigned) then
      let proof ← instantiateMVars (mkMVar target)
      if !proof.hasMVar && !proof.hasSorry then return true
    let mut residual := ""
    for q in (← getGoals).take 3 do
      let msg ← q.withContext do pure (← ppExpr (← q.getType)).pretty
      residual := residual ++ msg ++ "\n"
    event "branch" "open" residual plan
    return false) (fun e => do
      let msg ← e.toMessageData.toString
      let mut error := msg
      if msg.startsWith "internal exception" then
        if let some last := (← getThe Core.State).messages.toList.getLast? then
          error := msg ++ " " ++ (← last.data.toString)
      event "branch" "failed" (error.take 1400).toString plan
      return false)
  unless ok do sn.restore
  event "plan" (if ok then "success" else "miss") (toString ((← IO.monoMsNow) - wall))
    s!"{(← IO.getNumHeartbeats) - start} heartbeats"
  return ok

private def lemmaTry (m : Model) (kind statement : String) (plans : List String) : TacticM (Option String) := do
  if (← IO.monoMsNow) > (← ProofGraph.Global.deadline (m.start + 15000)) then return none
  let start ← IO.monoMsNow
  event "propose" kind statement
  let saved ← Tactic.saveState
  let result ← tryCatchRuntimeEx (do
    let .ok stx := Parser.runParserCategory (← getEnv) `term statement | throwError "invalid formula"
    let ty ← withoutRecover <| Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    unless (← isProp ty) && !ty.hasFVar && !ty.hasMVar do throwError "nonclosed formula"
    ProofGraph.observe "invariant" fun store => do
      let i ← store.intern ty "invariant"
      store.log "candidate" [("id",toJson i),("item",toJson (0:Nat)),("origin",toJson ("invariant." ++ kind))]
    let goals ← getGoals
    let hole ← mkFreshExprSyntheticOpaqueMVar ty
    for plan in plans do
      if !(← runPlan m hole.mvarId! plan) then continue
      let v ← instantiateMVars hole
      if v.hasFVar || v.hasMVar || v.hasSorry then throwError "unsafe proof"
      let n ← mkAuxDeclName `lhHelper
      addDecl (.thmDecl {name := n,levelParams := [],type := ty,value := v})
      let axs ← collectAxioms n
      unless axs.isEmpty do throwError "unexpected axioms {axs}"
      archiveHelper n
      m.algebra.set (← Flow.register (← m.algebra.get) n)
      Flow.emit "published" [("name",toJson n.toString),("origin",toJson ("invariant." ++ kind)),
        ("type",toJson statement),("used",toJson ((v.getUsedConstants.filter (·.toString.contains "lhHelper")).map Name.toString))]
      setGoals goals
      let deps := v.getUsedConstants.filter (·.toString.contains "lhHelper")
      event "candidate" "proved" (← ppExpr ty).pretty s!"{kind} {n} uses {deps}"
      event "proof" kind n.toString plan
      m.facts.modify fun fs => fs ++ [(kind,n.toString)]
      return some n.toString
    return none) (fun e => do
      event "candidate" "exception" statement (← e.toMessageData.toString)
      return none)
  if result.isNone then
    saved.restore
    event "candidate" "open" statement kind
  event "cost" kind (toString ((← IO.monoMsNow)-start)) statement
  return result

private def aim (m : Model) (goal : MVarId) (plans : List String) : TacticM Bool := do
  for p in plans do
    event "target" "attempt" "" p
    if ← runPlan m goal p then
      event "target" "proved" "" p
      return true
  return false

private def evalOn (o : Op) (args : List String) (v : String) : MetaM Bool :=
  withoutModifyingState do
    let term := mkAppN (mkConst o.n) (args.map fun s => mkConst s.toName).toArray
    isDefEq term (mkConst v.toName)

private structure Laws where
  maxs : List String := []
  mins : List String := []
  plus : List String := []
  cmps : List (String × String) := []
  choices : List String := []
  ands : List String := []
  deriving Inhabited

/-- Data classify possible scalar operations. No sample is ever a proof. -/
private def classify (m : Model) : TacticM Laws := do
  let mut a : Laws := {}
  let z := mkConst m.z.toName
  let one := mkApp (mkConst m.s.toName) z
  let two := mkApp (mkConst m.s.toName) one
  for f in m.ops do
    if f.inputs == [m.bit,m.num,m.num] && f.out == m.num then
      if ← isDefEq (mkApp3 (mkConst f.n) (mkConst m.yes.toName) one z) one then
        a := {a with choices := a.choices ++ [f.f]}
    if f.inputs == [m.bit,m.bit] && f.out == m.bit then
      if (← evalOn f [m.yes,m.yes] m.yes) && (← evalOn f [m.no,m.yes] m.no) &&
          (← evalOn f [m.yes,m.no] m.no) then
        a := {a with ands := a.ands ++ [f.f]}
    if f.inputs != [m.num,m.num] then continue
    let b := mkApp2 (mkConst f.n)
    if f.out == m.bit then
      let mut table := ""
      for e in [b z one,b one z,b one one] do
        table := table ++ (if ← isDefEq e (mkConst m.yes.toName) then "1" else "0")
      a := {a with cmps := a.cmps ++ [(f.f,table)]}
    if f.out == m.num then
      if (← isDefEq (b z one) one) && (← isDefEq (b one z) one) then
        if ← isDefEq (b one one) one then a := {a with maxs := a.maxs ++ [f.f]}
        if ← isDefEq (b one one) two then a := {a with plus := a.plus ++ [f.f]}
      if (← isDefEq (b z one) z) && (← isDefEq (b one z) z) && (← isDefEq (b one one) one) then
        a := {a with mins := a.mins ++ [f.f]}
  event "scalar" "classified" s!"max={a.maxs} min={a.mins} add={a.plus}" s!"tests={a.cmps} selectors={a.choices} conjunctions={a.ands}"
  return a

private def baseDefs (m : Model) (a : Laws) : List String :=
  m.defs.filter fun f => !(a.maxs ++ a.mins).contains f
private def laws (m : Model) (a : Laws) : TacticM Unit := do
  let N := allN m.num
  let z := m.z
  let suc := app m.s
  for f in a.plus ++ a.maxs ++ a.mins do
    let b := op2 f
    let alg := !(a.plus.contains f)
    let t := if a.mins.contains f then z else "x"
    for e in [b "x" z, b z "x"] do
      let _ ← lemmaTry m "boundary" (N "x" s!"{e} = {t}")
        [s!"intro x; cases x <;> {sm m.defs}",s!"intro x; induction x <;> {sm (m.defs ++ ["*"])}"]
    if alg then
      let mut plans := [s!"intro x y; {sm m.defs}"]
      for (c,_) in a.cmps do
        plans := plans ++ [s!"intro x y; {sm m.defs}; cases {c} x y <;> {sm m.defs}"]
      let _ ← lemmaTry m "successor" (N "x y" s!"{b (suc "x") (suc "y")} = {suc (b "x" "y")}") plans
    else
      let _ ← lemmaTry m "successor" (N "x y" s!"{b "x" (suc "y")} = {suc (b "x" "y")}")
        [s!"intro x y; induction x <;> {sm [f,"*"]}"]
    let d := baseDefs m a ++ (← facts m ["boundary","successor"]) ++ ["*"]
    let _ ← lemmaTry m "comm" (N "x y" s!"{b "x" "y"} = {b "y" "x"}")
      [s!"intro x y; induction x generalizing y <;> cases y <;> {sm d}",s!"intro x y; induction x <;> {sm d}"]
    let _ ← lemmaTry m "assoc" (N "x y w" s!"{b (b "x" "y") "w"} = {b "x" (b "y" "w")}")
      [s!"intro x y w; induction x generalizing y w <;> cases y <;> cases w <;> {sm d}",s!"intro x y w; induction x <;> {sm d}"]
    let comm ← facts m ["comm"]
    let assoc ← facts m ["assoc"]
    let profile ← m.algebra.get
    if !comm.isEmpty && !assoc.isEmpty && Tower.has profile `semigroup #[mkConst f.toName] &&
       Tower.has profile `comm #[mkConst f.toName] then
      let _ ← lemmaTry m "rotate" (N "x y w" s!"{b "x" (b "y" "w")} = {b "y" (b "x" "w")}")
        [s!"intro x y w; rw [← {assoc.getLast!}, {comm.getLast!} x y, {assoc.getLast!}]"]
    if alg then
      let _ ← lemmaTry m "idem" (N "x" s!"{b "x" "x"} = x") [s!"intro x; induction x <;> {sm d}"]


private def reductions (m : Model) (a : Laws) (ac := true) : TacticM (List String) := do
  return baseDefs m a ++ (← facts m (["flow","boundary","successor","idem","identity","fusion","tuple.eta",
    "combine","thread","components","scalar.reduce","projection","tuple.thread","fold.map","dominate","scalar.fold","nested","accumulator.map","projected.map","state.fact","test.map"] ++
    (if ac then ["assoc","comm","rotate"] else [])))

private def fields (m : Model) (ty : Name) : MetaM (List Op) := do
  let [c] ← ctors ty | return []
  let mut out := []
  for i in [: (← spine c).1.length] do
    for p in m.ops do
      if !p.proj || p.inputs != [ty] then continue
      let idx ← forallTelescope (← getConstInfo p.eqs[0]!).type fun _ e => do
        let some (_,a,b) := e.eq? | return none
        return a.appArg!.getAppArgs.idxOf? b
      if idx == some i then out := out ++ [p]
  return out

private def tuples (m : Model) (a : Laws) : TacticM Unit := do
  for ty in (m.ops.map (·.out)).eraseDups do
    let fs ← fields m ty
    if fs.length < 2 then continue
    let [c] ← ctors ty | continue
    if (← spine c).1.length != fs.length then continue
    let args := String.intercalate " " (fs.map fun p => app p.f "x")
    let _ ← lemmaTry m "tuple.eta" (allN ty "x" s!"{c} {args} = x") ["intro x; cases x <;> rfl"]
  let data := m.dataTy
  for f in m.ops do
    if !f.recur || f.out != data then continue
    if f.inputs != [data] && f.inputs != [data,data] then continue
    let e := if f.inputs.length == 1 then app f.f "x" else op2 f.f "x" "x"
    let _ ← lemmaTry m "identity" (allN data "x" s!"{e} = x") [s!"intro x; induction x <;> {sm (← reductions m a)}"]

private def observers (m : Model) (a : Laws) : TacticM Unit := do
  let folds := m.ops.filter fun o => o.recur && o.out == m.num && o.inputs.length == 1
  let ops := a.maxs ++ a.mins ++ a.plus
  for b in m.ops do
    if !b.recur || b.out == m.num || b.inputs != [b.out,b.out] then continue
    for f in folds do
      if f.inputs != [b.out] then continue
      for op in ops do
        let t := allN b.out "x y" s!"{app f.f (op2 b.f "x" "y")} = {op2 op (app f.f "x") (app f.f "y")}"
        let d ← reductions m a
        let z ← lemmaTry m "combine" t [s!"intro x y; induction y <;> {sm d}",s!"intro x y; induction x <;> {sm d}"]
        if z.isSome then break
  for tr in m.ops do
    if !tr.recur || tr.inputs != [m.dataTy] || tr.out == m.num || tr.out == m.bit then continue
    for u in folds do
      if u.inputs != [tr.out] then continue
      for h in folds do
        if h.inputs != [m.dataTy] || (u.n == h.n && tr.out == m.dataTy) then continue
        let t := allN m.dataTy "x" s!"{app u.f (app tr.f "x")} = {app h.f "x"}"
        let r ← lemmaTry m "fusion" t [s!"intro x; induction x <;> {sm (← reductions m a)}"]
        if r.isSome then break

/-- Build a relation on an accumulator of arbitrary type. For a product,
    enumerate a law per field and prove the entire constructor equation in
    one induction, with the incoming state universally quantified. -/
private def thread (m : Model) (a : Laws) : TacticM Unit := do
  for f in m.ops do
    if !f.recur || f.out == m.dataTy then continue
    let first := f.inputs == [f.out,m.dataTy]
    if !first && f.inputs != [m.dataTy,f.out] then continue
    let fs ← fields m f.out
    let lhs := if first then op2 f.f "v" "x" else op2 f.f "x" "v"
    let ops := a.maxs ++ a.mins ++ a.plus
    let stmt := fun r => allN m.dataTy "x" (allN f.out "v" s!"{lhs} = {r}")
    let tactic := s!"intro x v; induction x generalizing v <;> {sm (← reductions m a)}"
    for h in m.ops do
      if !h.recur || h.out != f.out || h.inputs != [m.dataTy] then continue
      if f.out == m.num then
        for op in ops do
          let r ← lemmaTry m "thread" (stmt (op2 op "v" (app h.f "x"))) [tactic]
          if r.isSome then return
      if let [p,q] := fs then
        if p.out != m.num || q.out != m.num then continue
        let [c] ← ctors f.out | continue
        let field := fun (o : Op) (op : String) => op2 op (app o.f "v") (app o.f (app h.f "x"))
        for op in ops do
          for op' in ops do
            let rhs := op2 c.toString (field p op) (field q op')
            let r ← lemmaTry m "tuple.thread" (stmt rhs) [tactic]
            if r.isSome then return


private def context (ns : List Name) (extra : Array Expr := #[]) : MetaM Simp.Context := do
  let mut rules : SimpTheorems := {}
  for n in ns do
    if let some es ← getEqnsFor? n then
      for e in es do rules ← rules.addConst e
    else rules ← rules.addConst n
  for h in extra do
    try rules ← rules.add (.other (← mkFreshUserName `invariant)) #[] h catch _ => pure ()
  Simp.mkContext {maxSteps := 2300, failIfUnchanged := false} #[rules] (← getSimpCongrTheorems)

private def clean (t : Expr) (ns : List String) : MetaM Expr := do
  return (← simp t (← context (ns.map String.toName))).1.expr

private def namedLaw (m : Model) (kind op : String) : TacticM (Option String) := do
  for n in ← facts m [kind] do
    let j ← forallTelescope (← getConstInfo n.toName).type fun _ e => do
      let some (_,l,_) := e.eq? | return false
      return l.isAppOf op.toName
    if j then return some n
  return none

/-- Instantiate an implication against a branch fact. No partially instantiated
    theorem enters the closure. -/
private def forwardOne (fn fact : Expr) : MetaM (Option Expr) := withoutModifyingState do
  try
    if fn.isFVar then
      let .forallE _ prem _ _ ← whnf (← inferType fn) | return none
      if ← isDefEq prem (← inferType fact) then return some (mkApp fn fact)
      return none
    let (args,_,_) ← forallMetaTelescope (← inferType fn)
    if args.isEmpty then return none
    let cond ← inferType args.back!
    if !cond.isAppOf `Eq then return none
    let ft ← whnf (← inferType fact)
    if cond.appFn!.appArg!.getAppFn != ft.appFn!.appArg!.getAppFn then return none
    unless ← isDefEq cond ft do return none
    let v ← instantiateMVars (mkAppN fn (args.pop.push fact))
    return if v.hasMVar then none else some v
  catch _ => return none

private def propagate (ctx : Simp.Context) (imps : List Name) : MetaM (Array Expr) := do
  let mut hs := #[]
  let mut rules := imps.map mkConst'
  for d in ← localDeclarations do
    if !(← isProp d.type) then continue
    let tp ← whnf (← instantiateMVars d.type)
    if tp.isForall then rules := d.toExpr :: rules
    if tp.isAppOf `Eq then
      let (r,_) ← simp tp ctx
      let v ← if let some p := r.proof? then mkEqMP p d.toExpr else pure d.toExpr
      if tp != r.expr then hs := hs.push d.toExpr
      hs := hs.push (← mkExpectedTypeHint v r.expr)
  for i in [:48] do
    let some h := hs[i]? | break
    for fn in rules do
      let some r ← forwardOne fn h | continue
      let t ← whnf (← inferType r)
      if t.isAppOf `Eq && !(← hs.anyM fun u => do pure ((← inferType u) == t)) then
        hs := hs.push r
        let (normal,_) ← simp t ctx
        if normal.expr != t && normal.expr.isAppOf `Eq then
          if let some p := normal.proof? then hs := hs.push (← mkEqMP p r)
  return hs
where
  mkConst' (n : Name) := mkConst n

private structure Edge where
  l : Expr
  r : Expr
  proof : Expr

/-- Every edge l ≤ r is represented by a kernel proof of op l r = r.
    Compose along paths using the checked associativity law. -/
private def closeEdges (f assoc : Expr) (edges : Array Edge) : MetaM (Array Edge) := do
  let mut es := edges
  for _ in [:5] do
    let k := es.size
    for a in es do
      for b in es do
        if a.r != b.l || a.l == b.r || es.any (fun e => e.l == a.l && e.r == b.r) then continue
        let q ← mkCongrArg (mkApp f a.l) (← mkEqSymm b.proof)
        let p ← mkEqTrans q (← mkEqSymm (mkApp3 assoc a.l a.r b.r))
        let v ← withLocalDeclD `z (← inferType a.r) fun z => mkLambdaFVars #[z] (mkApp2 f z b.r)
        let p ← mkEqTrans p (← mkCongrArg v a.proof)
        es := es.push ⟨a.l,b.r,← mkEqTrans p b.proof⟩
    if k == es.size then break
  return es

private partial def subs (e : Expr) : List Expr :=
  if e.isApp then e :: (e.getAppArgs.toList.flatMap subs) else [e]

private def orderStep (g : MVarId) (op asso comm : Name) (links : List Name) (hyps : Array Expr) : MetaM Bool := g.withContext do
  let f := mkConst op
  let mut hs := hyps
  let mut terms := subs (← g.getType)
  for h in hyps do terms := terms ++ subs (← inferType h)
  for n in links do
    let p := mkConst n
    let (arity,head) ← forallTelescope (← inferType p) fun xs t => do
      let some (_,l,r) := t.eq? | return (0,none)
      let a := l.appFn!.appArg!
      return (xs.size, (if xs.size == 1 then r else if a.isApp then a else r).getAppFn.constName?)
    let some b := head | continue
    for t in terms.eraseDups do
      if !t.isAppOfArity b arity then continue
      let q := mkAppN p t.getAppArgs
      hs := hs.push q
  let mut edges := #[]
  let mut other := #[]
  for h in hs do
    let some (_,u,v) := (← whnf (← inferType h)).eq? | continue
    if u.isAppOfArity op 2 && u.appArg! == v then
      edges := edges.push (Edge.mk u.appFn!.appArg! v h)
    else if u.isAppOfArity op 2 && u.appFn!.appArg! == v then
      edges := edges.push (Edge.mk u.appArg! v (← mkEqTrans (mkApp2 (mkConst comm) u.appArg! v) h))
    else
      other := other.push h
  edges ← closeEdges f (mkConst asso) edges
  for e in edges do
    other := other.push e.proof
    other := other.push (← mkEqTrans (mkApp2 (mkConst comm) e.r e.l) e.proof)
  for p in other do
    if (← inferType p) == (← g.getType) then
      g.assign p
      return true
  let (sub,_) ← simpTarget g (← context [] other)
  if let some q := sub then
    try q.refl
    catch _ =>
      let ty ← q.withContext do ppExpr (← q.getType)
      let tree ← hs.mapM fun h => do pure (← ppExpr (← inferType h)).pretty
      let types ← edges.mapM fun e => do pure (← ppExpr (← inferType e.proof)).pretty
      logSearchEvent <| Json.mkObj [("phase",toJson "order"),("status",toJson "open"),("gap",toJson ty.pretty),("detail",toJson (tree,types))]
      throwError "residual after {edges.size} order edges: {ty}"
  return true

elab "inv_order" op:ident asso:ident comm:ident "[" ds:ident,* "]" "[" is:ident,* "]" "[" ls:ident,* "]" : tactic =>
  withMainContext do
    let ctx ← context (ds.getElems.toList.map (·.getId))
    let hs ← propagate ctx (is.getElems.toList.map (·.getId))
    let (some g,_) ← simpTarget (← getMainGoal) ctx | replaceMainGoal []
    let branch ← g.withContext do ppExpr (← g.getType)
    let closure ← hs.mapM fun h => do pure (← ppExpr (← inferType h)).pretty
    event "guard" "propagation" branch.pretty (toString closure)
    let _ ← orderStep g op.getId asso.getId comm.getId (ls.getElems.toList.map (·.getId)) hs
    event "guard" "closed" branch.pretty
    replaceMainGoal []

private def orderLaws (m : Model) (a : Laws) (op : String) : TacticM (Option String) := do
  let some assoc ← namedLaw m "assoc" op | return none
  let some comm ← namedLaw m "comm" op | return none
  let some idem ← namedLaw m "idem" op | return none
  let N := allN m.num
  let b := op2 op
  let d ← reductions m a false
  let k := "link." ++ op
  for (arg,step) in [("x",s!"rw [← {assoc}, {idem}]"),("y",s!"rw [{comm} x y, ← {assoc}, {idem}]")] do
    let _ ← lemmaTry m k (N "x y" s!"{b arg (b "x" "y")} = {b "x" "y"}") [s!"intro x y; {step}"]
  for dual in (if a.maxs.contains op then a.mins else a.maxs) do
    for v in ["x","y"] do
      let _ ← lemmaTry m k (N "x y" s!"{b (op2 dual "x" "y") v} = {v}")
        [s!"intro x y; induction x generalizing y <;> cases y <;> {sm d}"]
  for (c,t) in a.cmps do
    if !["100","101","010","011"].contains t then continue
    let small := t.startsWith "1" == a.maxs.contains op
    let lhs := if small then b "x" "y" else b "y" "x"
    let rhs := if small then "y" else "x"
    let stmt := N "x y" s!"{op2 c "x" "y"} = {m.yes} → {lhs} = {rhs}"
    let some succ ← namedLaw m "successor" op | continue
    let direct := s!"intro x y; induction x generalizing y <;> cases y <;> intro h <;> first | rfl | contradiction | (rename_i a ih b; rw [{succ}]; exact congrArg {m.s} (ih b h)) | cases h"
    let _ ← lemmaTry m "order.guard" stmt
      [direct,s!"intro x y h; {sm m.defs}",s!"intro x y; induction x generalizing y <;> cases y <;> intro h <;> first | contradiction | ({sm d} <;> first | contradiction | (apply_assumption <;> assumption))"]
  let make ← pure s!"inv_order {op} {assoc} {comm} [{names d}] [{names (← facts m ["preservation","order.guard","guard.left","guard.right"])}]"
  let mut links ← facts m [k]
  let os := m.ops.filter fun f => f.inputs == [m.dataTy] && f.out == m.num && f.recur
  for f in os do
    for g in os do
      if f.n == g.n then continue
      let step := make ++ " [" ++ names links ++ "]"
      let r ← lemmaTry m k (allN m.dataTy "x" s!"{b (app f.f "x") (app g.f "x")} = {app g.f "x"}")
        [s!"intro x; induction x <;> {step}"]
      if let some link := r then links := links ++ [link]
  return some (make ++ " [" ++ names links ++ "]")

/-- Move a checked guard through the actual constructor fields. Only
    obligations discharged by unfolding or checked implications survive. -/
elab "inv_preserve" "[" defs:ident,* "]" "[" links:ident,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let ctx ← context (defs.getElems.toList.map (·.getId))
  let hs ← propagate ctx (links.getElems.toList.map (·.getId))
  let (target,_) ← simp (← g.getType) ctx
  for h in hs do
    if ← isDefEq (← inferType h) target.expr then
      g.assign (← if let some pr := target.proof? then mkEqMPR pr h else pure h)
      replaceMainGoal []
      return
  throwError "no matching checked guard consequence"

private def preservation (m : Model) (guard : Expr) : TacticM Unit := do
  if !m.flow.active `preservation || !guard.isApp || guard.appArg! != m.x then return
  let some predicate := guard.getAppFn.constName? | return
  let links ← facts m ["guard.left","guard.right"]
  let step := s!"inv_preserve [{names m.defs}] [{names links}]"
  for c in ← ctors m.dataTy do
    let (tys,_) ← spine c
    let vs := (List.range tys.length).map fun i => s!"w{i}"
    let binders := (vs.zip tys).map fun (x,k) => s!"({x} : {k})"
    for x in vs, k in tys do
      if k != m.dataTy then continue
      let intro := "intro " ++ String.intercalate " " vs
      let pred := fun t => app predicate.toString t ++ " = " ++ m.yes
      let parent := "(" ++ c.toString ++ " " ++ String.intercalate " " vs ++ ")"
      let stmt := "∀ " ++ String.intercalate " " binders ++ ", " ++ pred parent ++ " → " ++ pred x
      let _ ← lemmaTry m "preservation" stmt [s!"{intro} h; {step}",
        s!"{intro}; cases {x} <;> intro h <;> first | rfl | {step} | ({sm m.defs} <;> assumption)"]

elab "inv_child" ty:ident : tactic => withMainContext do
  let g ← getMainGoal
  for d in (← localDeclarations).reverse do
    if d.type.isConstOf ty.getId && (← g.getType).containsFVar d.fvarId then
      replaceMainGoal ((← g.cases d.fvarId).toList.map (·.mvarId))
      return
  throwError "no recursive child"

private def guards (m : Model) (a : Laws) (g : MVarId) : TacticM Bool := do
  let d ← reductions m a false
  let l ← clean m.left d
  let r ← clean m.right d
  let #[guard,u,otherwise] := l.getAppArgs | return false
  let #[guard',v,otherwise'] := r.getAppArgs | return false
  if l.getAppFn != r.getAppFn || guard != guard' || otherwise != otherwise' then return false
  let some selector := l.getAppFn.constName? | return false
  if !a.choices.contains selector.toString then return false
  for f in a.ands do
    for (kind,t) in [("guard.left","u"),("guard.right","v")] do
      let _ ← lemmaTry m kind (allN m.bit "u v" s!"{op2 f "u" "v"} = {m.yes} → {t} = {m.yes}")
        ["intro u v; cases u <;> cases v <;> intro h <;> first | rfl | contradiction"]
  let arg := (← ppExpr m.x).pretty
  let toStr := fun (e : Expr) => do pure ((← ppExpr e).pretty.replace arg "x")
  preservation m guard
  let premise ← toStr guard
  let ty := allN m.dataTy "x" s!"{premise} = {m.yes} → {← toStr u} = {← toStr v}"
  let preserved ← facts m ["preservation"]
  let mut plans := [s!"intro x; induction x <;> intro h <;> {sm (preserved ++ d)}"]
  for op in a.maxs ++ a.mins do
    if let some p ← orderLaws m a op then
      plans := plans ++ [s!"intro x; induction x <;> intro h <;> {p}"]
      if !preserved.isEmpty then
        plans := plans ++ [s!"intro x; induction x <;> intro h <;> first | {p} | (inv_child {m.dataTy} <;> {p})"]
  let some law ← lemmaTry m "conditional" ty plans | return false
  let hd := (← ppExpr guard).pretty
  aim m g [s!"{sm d}; cases hx : {hd} <;> {sm d} <;> exact {law} {arg} hx"]


elab "inv_snapshot" : tactic => withMainContext do
  let g ← getMainGoal
  let hs ← (← localDeclarations).filterMapM fun d => do
    if ← isProp d.type then return some (← ppExpr d.type).pretty
    return none
  event "residual" "open" (← ppExpr (← g.getType)).pretty (toString hs)

private def indPlan (m : Model) (ty : Name) (vars : String) (mode : String)
    (work : String) (paired splitBit : Bool) : MetaM String := do
  let mut script := "intro x; " ++ mode ++ " x" ++ vars ++ " with"
  for c in ← ctors ty do
    let (args,_) ← spine c
    let mut names := []
    let mut after := ""
    let mut bits := []
    for t in args, i in [:args.length] do
      let n := s!"arg{i}"
      names := names ++ [n]
      if splitBit && (t == m.bit || (t == m.num && !args.contains ty && mode == "induction")) then bits := bits ++ [n]
    if mode == "induction" then
      for t in args, i in [:args.length] do
        if t == ty then
          names := names ++ [s!"ih{i}"]
          if paired then after := after ++ s!"rcases ih{i} with ⟨a{i}, b{i}⟩; "
    let bitCases := String.join (bits.map fun n => s!"cases {n} <;> ")
    script := script ++ s!"\n| {c.getString!} {String.intercalate " " names} => {after}{bitCases}{work} <;> inv_snapshot"
  return script

private def selectors (m : Model) (a : Laws) : TacticM Unit := do
  let N := allN m.num
  for gate in a.choices do
    for (c,t) in a.cmps do
      for (b,u) in a.cmps do
        if t >= u || (t.toList.zip u.toList).any (fun (p,q) => p == q) then continue
        let stmt := N "x y p q" s!"{gate} ({c} x y) p q = {gate} ({b} x y) q p"
        let _ ← lemmaTry m "scalar.reduce" stmt [s!"intro x y p q; induction x generalizing y <;> cases y <;> {sm m.defs}"]
      for (l,r) in [("x",m.z),(m.z,"x")] do
        for (p,q) in [(l,r),(r,l)] do
          let stmt := N "x" s!"{gate} ({c} {l} {r}) {p} {q} = x"
          let _ ← lemmaTry m "scalar.reduce" stmt ["intro x; cases x <;> rfl"]
  if m.ops.any (fun f => f.inputs == [m.bit,m.dataTy]) then
    for o in m.ops do
      if o.inputs != [m.bit,m.bit] || o.out != m.bit then continue
      for y in [m.yes,m.no] do
        for e in [op2 o.f y "x",op2 o.f "x" y] do
          for z in ["x",y] do
            if (← lemmaTry m "scalar.reduce" (allN m.bit "x" s!"{e} = {z}") ["intro x; cases x <;> rfl"]).isSome then break
      let _ ← lemmaTry m "scalar.reduce" (allN m.bit "x" s!"{o.f} x x = x") ["intro x; cases x <;> rfl"]

private def exprText (m : Model) (e : Expr) : MetaM String := do
  let x := (← ppExpr m.x).pretty
  return (← ppExpr e).pretty.replace x "x"

/-- Pair the exposed observation with each compatible observation of the
    hidden state. Both equations are quantified before any proof attempt. -/
private def joint (m : Model) (a : Laws) (g : MVarId) (l r : String)
    (partners : List (String × String)) : TacticM Bool := do
  let x := (← ppExpr m.x).pretty
  for (p,q) in partners.eraseDups.take 24 do
    let ty := allN m.dataTy "x" s!"({l} = {r}) ∧ ({p} = {q})"
    let mut plans := []
    for ac in [false,true] do
      let d ← reductions m a ac
      let step ← indPlan m m.dataTy "" "induction" s!"constructor <;> {sm d}" true true
      plans := plans ++ [step]
    let some both ← lemmaTry m "simultaneous" ty plans | continue
    let d ← reductions m a false
    if ← aim m g [s!"{sm d}; rw [({both} {x}).1]",s!"exact ({both} {x}).1"] then return true
  return false

private def pairs (m : Model) (a : Laws) (g : MVarId) : TacticM Bool := do
  let d ← reductions m a false
  let mut l ← clean m.left d
  let mut r ← clean m.right d
  if l.getAppNumArgs == 3 && l.getAppFn == r.getAppFn && r.getAppNumArgs == 3 then
    l := l.getAppArgs[1]!
    r := r.getAppArgs[1]!
  if !r.isApp then return false
  let some top := r.getAppFn.constName? | return false
  let some view := m.ops.find? (fun p => p.proj && p.n == top) | return false
  let fs ← fields m view.inputs.head!
  let state ← exprText m r.appArg!
  let x := "x"
  let lt ← exprText m l
  let rt ← exprText m r
  let mut ps := []
  -- Prioritise a sibling projection when the transition producing the
  -- observed field reads that projection from a recursive result.
  let mut reads := #[]
  for stateOp in m.flow.views `state do
    let some fn := stateOp.args[0]!.constName? | continue
    let some equations ← getEqnsFor? fn | continue
    for eq in equations do
      let used ← forallTelescope (← getConstInfo eq).type fun _ body => do
        let some (_,_,rhs) := body.eq? | return #[]
        let some expr := rhs.getAppArgs[fs.findIdx (·.n == view.n)]? | return #[]
        if !expr.getUsedConstants.contains fn then return #[]
        return expr.getUsedConstants
      reads := reads ++ used
  Flow.emit "state" [("projection",toJson view.f),("reads",toJson (fs.filterMap fun p =>
    if reads.contains p.n then some p.f else none))]
  let fs := fs.mergeSort fun p q => reads.contains p.n || !reads.contains q.n
  for p in fs do
    if p.n == view.n then continue
    let right := app p.f ("(" ++ state ++ ")")
    for fn in m.ops do
      if !fn.recur then continue
      if fn.inputs == [m.bit,m.dataTy] && fn.out == m.bit && p.out == m.num && view.out == m.bit then
        for (test,id) in a.cmps do
          if id != "001" then continue
          let cond := op2 test right m.z
          for comb in m.ops do
            if comb.inputs != [m.bit,m.bit] || comb.out != m.bit then continue
            let goal := allN m.dataTy "x" s!"{comb.f} ({rt}) {cond} = {rt}"
            let _ ← lemmaTry m "components" goal [← indPlan m m.dataTy "" "cases" (sm d) false true]
          for b in [m.no,m.yes] do ps := ps ++ [(op2 fn.f b x,cond)]
      if fn.inputs == [m.dataTy] && fn.out == p.out && !fn.proj then
        ps := ps ++ [(app fn.f x,right)]
      if fn.inputs.length == 1 && fn.out == p.out && !fn.proj then
        for tr in m.ops do
          if tr.inputs == [m.dataTy] && tr.out == fn.inputs.head! && tr.recur && tr.out != m.dataTy then
            ps := ps ++ [(app fn.f (app tr.f x),right)]
      if fn.inputs == [m.dataTy] && fn.out != m.dataTy then
        for tr in m.ops do
          if tr.inputs != [fn.out] || !tr.recur || tr.out == m.num then continue
          for fld in ← fields m tr.out do
            if fld.out != p.out then continue
            ps := ps ++ [(app fld.f (app tr.f (app fn.f x)),right)]
  event "state" "partners" s!"{lt} = {rt}" (toString ps)
  joint m a g lt rt ps


/-- Discover scalar relations over sums and comparison-defined selectors.
    Each law is attempted before being supplied to the state search. -/
private def scalarExtras (m : Model) (a : Laws) : TacticM Unit := do
  let N := allN m.num
  for gate in a.choices do
    let _ ← lemmaTry m "scalar.fold" (allN m.bit "p" (N "x y" s!"{gate} p ({m.s} x) ({m.s} y) = {m.s} ({gate} p x y)"))
      ["intro p x y; cases p <;> rfl"]
    for (c,t) in a.cmps do
      if !["100","010","101","011"].contains t then continue
      let (u,v) := if t.startsWith "1" then ("y","x") else ("x","y")
      for f in a.maxs do
        let _ ← lemmaTry m "scalar.fold" (N "x y" s!"{gate} ({c} x y) {u} {v} = {f} x y") ["intro x y; rfl"]
  for add in a.plus do
    let sum := op2 add "x" "y"
    let d ← reductions m a false
    for maxOp in a.maxs do
      let some c ← namedLaw m "comm" add | continue
      let some t ← namedLaw m "comm" maxOp | continue
      let some h ← lemmaTry m "dominate" (N "x y" s!"{maxOp} x {sum} = {sum}") [s!"intro x y; induction x <;> {sm d}"] | continue
      let _ ← lemmaTry m "dominate" (N "x y" s!"{maxOp} {sum} x = {sum}") [s!"intro x y; rw [{t}, {h}]"]
      let _ ← lemmaTry m "dominate" (N "x y" s!"{maxOp} y {sum} = {sum}") [s!"intro x y; rw [{c} x y, {h}]"]
      let _ ← lemmaTry m "dominate" (N "x y" s!"{maxOp} {sum} y = {sum}") [s!"intro x y; rw [{t}, {c} x y, {h}]"]
    for (cmp,table) in a.cmps do
      if table == "100" then
        let _ ← lemmaTry m "scalar.reduce" (N "x y" s!"{cmp} {sum} y = {m.no}")
          [s!"intro x y; induction y <;> {sm d}"]
        let _ ← lemmaTry m "scalar.reduce" (N "x y" s!"{cmp} x {sum} = {cmp} {m.z} y")
          [s!"intro x y; induction x <;> {sm d}"]
        for gate in a.choices do
          let _ ← lemmaTry m "dominate" (N "x y" s!"{gate} ({cmp} {m.z} y) {sum} x = {sum}")
            [s!"intro x y; cases y <;> {sm d}"]
          let _ ← lemmaTry m "dominate" (N "x y" s!"{gate} ({cmp} x {sum}) {sum} x = {sum}")
            [s!"intro x y; induction x <;> {sm (← reductions m a false)}"]
      if table == "001" then
        let _ ← lemmaTry m "scalar.reduce" (N "x" s!"{cmp} x x = {m.yes}") [s!"intro x; induction x <;> {sm d}"]
      if table == "011" then
        let _ ← lemmaTry m "scalar.reduce" (N "x" s!"{cmp} x {m.z} = {m.yes}") ["intro x; cases x <;> rfl"]
  for o in m.ops do
    if o.inputs == [m.num] && o.out == m.num then
      let _ ← lemmaTry m "scalar.reduce" (N "x" s!"{o.f} x = x") ["intro x; cases x <;> rfl"]
  for f in m.ops do
    if f.inputs.length != 1 || !f.recur then continue
    let fs ← fields m f.out
    if fs.length < 2 then continue
    let source := f.inputs.head!
    for c in ← ctors source do
      if (← spine c).1 != [m.num] then continue
      for p in fs do
        if p.out != m.num then continue
        let _ ← lemmaTry m "scalar.reduce" (N "x" s!"{p.f} ({f.f} ({c} x)) = x") ["intro x; cases x <;> rfl"]

private def projected (m : Model) (a : Laws) : TacticM Unit := do
  for h in m.ops do
    if !h.recur || h.inputs.length != 1 then continue
    let ty := h.inputs.head!
    let fs ← fields m h.out
    let fs := if (← inferType m.right).isConstOf h.out then fs.reverse else fs
    if fs.length < 2 then continue
    for p in fs do
      if p.out != m.bit then continue
      for b in [m.yes,m.no] do
        let r ← lemmaTry m "projection" (allN ty "x" s!"{p.f} ({h.f} x) = {b}")
          [s!"intro x; induction x <;> {sm (← reductions m a false)}"]
        if r.isSome then break
    let mut frozen := []
    for i in [:fs.length] do
      let p := fs[i]!
      if p.out != m.num then continue
      for q in (fs.drop (i+1)).reverse do
        if q.out != m.num then continue
        let t := allN ty "x" s!"{p.f} ({h.f} x) = {q.f} ({h.f} x)"
        let mut plans := []
        for ac in [false,true] do
          let d ← reductions m a ac
          plans := plans ++ [s!"intro x; induction x <;> {sm d}",
            ← indPlan m ty "" "induction" (sm d) false false]
          for c in ← ctors ty do
            if (← spine c).1 == [m.num] then
              plans := plans ++ [s!"intro x; induction x <;> first | (rename_i u; cases u <;> rfl) | {sm d}"]
        if (← lemmaTry m "components" t plans).isSome then
          frozen := frozen ++ [p.n]
          break
    for p in fs do
      if frozen.contains p.n || p.out != m.num then continue
      let agg := fun x => app p.f (app h.f x)
      for cat in m.ops do
        if !cat.recur || cat.out != ty || cat.inputs != [ty,ty] then continue
        for op in a.plus ++ a.maxs do
          let stmt := allN ty "x y" s!"{agg (op2 cat.f "x" "y")} = {op2 op (agg "x") (agg "y")}"
          let d ← reductions m a
          let r ← lemmaTry m "projected.map" stmt [s!"intro x y; induction y <;> {sm d}",s!"intro x y; induction x <;> {sm d}"]
          if r.isSome then break


/-- Search for composition laws when a traversal writes into a second
    datatype before the result is observed. Vary the continuation argument. -/
private def nested (m : Model) (a : Laws) (g : MVarId) : TacticM Bool := do
  let ty := (← inferType m.right).getAppFn.constName!
  let fs ← fields m ty
  if fs.length != 2 then return false
  let src := m.dataTy
  let [_] ← ctors ty | return false
  for w in m.ops do
    if !w.recur || w.inputs != [src] || w.out == src || w.out == ty then continue
    for acc in m.ops do
      if !acc.recur || acc.inputs != [w.out,src] || acc.out != w.out then continue
      for f in m.ops do
        if !f.recur || f.inputs != [w.out] || f.out != ty then continue
        for h in m.ops do
          if !h.recur || h.inputs != [src] || h.out != ty then continue
          for p in fs do
            if p.out != m.num then continue
            let read := fun t => app p.f (app f.f t)
            let state := app p.f (app h.f "x")
            for combine in a.plus ++ a.maxs do
              let stmt := allN src "x" (allN w.out "v" s!"{read (op2 acc.f "v" "x")} = {op2 combine (read "v") state}")
              let d ← reductions m a
              let some _ ← lemmaTry m "accumulator.map" stmt [s!"intro x v; induction x generalizing v <;> {sm d}"] | continue
              let proj ← lemmaTry m "nested" (allN src "x" s!"{read (app w.f "x")} = {state}")
                [s!"intro x; induction x <;> {sm (← reductions m a)}"]
              if proj.isNone then continue
              let q := fs[0]!
              let r := fs[1]!
              let ext := allN ty "u v" s!"{q.f} u = {q.f} v → {r.f} u = {r.f} v → u = v"
              let some law ← lemmaTry m "tuple.ext" ext [s!"intro u v; cases u; cases v; intro h k; {sm [q.f,r.f]}"] | continue
              if ← aim m g [s!"apply {law} <;> {sm (← reductions m a)}"] then return true
  return false


/-- Split only a tested scalar, using a fresh variable for every occurrence.
    The generalization creates a stronger goal, discharged in both cases. -/
elab "inv_split_test" num:ident bit:ident : tactic => withMainContext do
  let g ← getMainGoal
  let mut terms := #[]
  for e in subs (← g.getType) do
    if e.getAppNumArgs != 2 || !(← inferType e).isConstOf bit.getId then continue
    for v in e.getAppArgs do
      if !v.hasFVar || terms.contains v || !(← inferType v).isConstOf num.getId then continue
      let some n := v.getAppFn.constName? | continue
      if let some (.ctorInfo _) := (← getEnv).find? n then continue
      terms := terms.push v
  if terms.isEmpty then return
  -- Generalize the first two scalar tests of the outer selector first.
  -- Splitting nested fallback values independently loses equalities.
  terms := terms.extract 0 2
  let (xs,goal) ← g.generalize (terms.map fun e => {expr := e})
  let mut goals := [goal]
  for x in xs do
    let mut next := []
    for h in goals do
      let cs ← h.withContext do h.cases x
      next := next ++ (cs.toList.map (·.mvarId))
    goals := next
  replaceMainGoal goals

private def smallInputs (m : Model) (ty : Name) : MetaM (List Expr) := do
  let zero := mkConst m.z.toName
  let one := mkApp (mkConst m.s.toName) zero
  let mut xs := []
  for c in ← ctors ty do
    let (args,_) ← spine c
    if args == [m.num] then
      for v in [zero,one,mkApp (mkConst m.s.toName) one] do xs := xs ++ [mkApp (mkConst c) v]
  let mut out := xs
  if xs.isEmpty then return []
  for c in ← ctors ty do
    let (args,_) ← spine c
    if !args.contains ty || !args.all (fun n => n == ty || n == m.num) then continue
    for x in xs do
      for y in xs.take 2 do
        let mut term := mkConst c
        let mut lead := true
        for n in args do
          term := mkApp term (if n == m.num then one else if lead then x else y)
          if n == ty then lead := false
        out := out ++ [term]
  return out

private def tests (m : Model) (a : Laws) : TacticM Unit := do
  for (eq,t) in a.cmps do
    if t != "001" then continue
    for join in a.plus ++ a.maxs do
      for conj in a.ands do
        let zero := fun x => op2 eq x m.z
        let stmt := allN m.num "x y" s!"{zero (op2 join "x" "y")} = {op2 conj (zero "x") (zero "y")}"
        let _ ← lemmaTry m "test.map" stmt [s!"intro x y; cases x <;> cases y <;> {sm (← reductions m a false)}"]
    for f in m.ops do
      if f.inputs != [m.bit,m.bit] || f.out != m.bit then continue
      for y in [m.yes,m.no] do
        for e in [op2 f.f y "x",op2 f.f "x" y] do
          for z in ["x",y] do
            if (← lemmaTry m "scalar.reduce" (allN m.bit "x" s!"{e} = {z}") ["intro x; cases x <;> rfl"]).isSome then break

private def sampleRelations (m : Model) (a : Laws) (fn pivot : Op)
    (fs : List Op) (xs : List Expr) : TacticM (List String) := do
  let mut out := []
  let obs := fun (o : Op) x => mkApp (mkConst o.n) (mkApp (mkConst fn.n) x)
  let key := fun (o : Op) => app o.f (app fn.f "x")
  for f in fs do
    if f.n == pivot.n || f.out != pivot.out then continue
    let p := key f
    let q := key pivot
    if ← xs.allM (fun x => isDefEq (obs f x) (obs pivot x)) then
      out := out ++ [s!"{p} = {q}"]
      continue
    let mut hit := false
    for op in a.plus do
      if ← xs.allM (fun x => isDefEq (obs f x) (mkApp2 (mkConst op.toName) (obs pivot x) (obs pivot x))) then
        out := out ++ [s!"{p} = {op2 op q q}"]
        hit := true
        break
    if hit then continue
    for (test,code) in a.cmps do
      if code != "001" then continue
      let check := fun e => mkApp2 (mkConst test.toName) e (mkConst m.z.toName)
      if ← xs.allM (fun x => isDefEq (check (obs f x)) (check (obs pivot x))) then
        out := out ++ [s!"{op2 test p m.z} = {op2 test q m.z}"]
        break
  return out

/-- Synthesize joint assertions when several stored fields track the same
    quantity, a doubled value, or a shared zero condition. -/
private def families (m : Model) (a : Laws) : TacticM Unit := do
  for f in m.ops do
    if f.inputs != [m.dataTy] || !f.recur then continue
    let fs ← fields m f.out
    if fs.length < 3 || !fs.all (·.out == m.num) then continue
    let xs ← smallInputs m m.dataTy
    if xs.isEmpty then continue
    tests m a
    for p in fs.reverse do
      let ps ← sampleRelations m a f p fs xs
      event "state" "screened" p.f s!"{xs.length} examples, {ps}"
      if ps.length < 2 then continue
      let ty := allN m.dataTy "x" (String.intercalate " ∧ " (ps.map fun h => "(" ++ h ++ ")"))
      let loc := fun (j : Nat) => String.intercalate ", " ((List.range ps.length).map fun k => s!"h{j}_{k}")
      let mut plans := []
      for ac in [false,true] do
        let d ← reductions m a ac
        let mk := "refine ⟨" ++ String.intercalate ", " (List.replicate ps.length "?_") ++ "⟩"
        let work := s!"{mk} <;> {sm d} <;> inv_split_test {m.num} {m.bit} <;> {sm d}"
        let mut plan ← indPlan m m.dataTy "" "induction" work true false
        for j in [:8] do
          plan := plan.replace s!"⟨a{j}, b{j}⟩" s!"⟨{loc j}⟩"
        plans := plans ++ [plan]
      let some bundle ← lemmaTry m "simultaneous.family" ty plans | continue
      for ps' in ps, j in [:ps.length] do
        let access := String.join (List.replicate j ".2") ++ (if j+1 == ps.length then "" else ".1")
        let _ ← lemmaTry m "state.fact" (allN m.dataTy "x" ps') [s!"intro x; exact ({bundle} x){access}"]
      break

/- Synthesis for a scalar observation under a transformation of an intermediate
   datatype. Learn a second fold from the change in that observation. -/
private def numeral? (m : Model) (e : Expr) : MetaM (Option Nat) := withTransparency .all do
  let mut t := e
  for i in [:33] do
    let v ← whnf t
    if v.isConstOf m.z.toName then return some i
    if !v.isAppOf m.s.toName then return none
    t := v.appArg!
  return none

private structure ShapeCase where
  ctor : Name
  types : List Name
  inputs : List Nat
  recs : List Nat
  deriving Inhabited

private def foldCases (m : Model) (ty : Name) : MetaM (List ShapeCase) := do
  let mut cs := []
  for c in ← ctors ty do
    let (args,_) ← spine c
    if args.length > 6 then return []
    let is := List.range args.length
    cs := cs ++ [ShapeCase.mk c args (is.filter fun i => args[i]! == m.num)
      (is.filter fun i => args[i]! == ty)]
  return cs

/-- Vary one field at a time on ground inputs. For a recursive child the
    corresponding variable is its own observed difference. No proof facts
    are obtained from evaluations. -/
private def observations (m : Model) (ty : Name) (read step : Expr)
    (cs : List ShapeCase) : MetaM (List Discovery.Branch) := do
  let z := mkConst m.z.toName
  let one := mkApp (mkConst m.s.toName) z
  let scalars := [z,one,mkApp (mkConst m.s.toName) one]
  let mut rows : Array (List Discovery.Row) := Array.replicate cs.length []
  let mut children : List (Expr × Nat) := []
  for _ in [:3] do
    let pool := children
    for c in cs, idx in [:cs.length] do
      if !c.recs.isEmpty && pool.isEmpty then continue
      let mut defaults := #[]
      for u in c.types do
        if u == m.num then defaults := defaults.push z
        else if u == ty then defaults := defaults.push pool.head!.1
        else
          let [unit] ← ctors u | return []
          unless (← spine unit).1.isEmpty do return []
          defaults := defaults.push (mkConst unit)
      let mut probes := #[defaults]
      for i in c.inputs do
        for v in scalars.drop 1 do probes := probes.push (defaults.set! i v)
      for i in c.recs do
        for (t,_) in pool.drop 1 do probes := probes.push (defaults.set! i t)
      for args in probes do
        let x := mkAppN (mkConst c.ctor) args
        let some pre ← numeral? m (mkApp read x) | return []
        let some post ← numeral? m (mkApp read (mkApp step x)) | return []
        if pre > post then return []
        let mut vs := []
        for i in c.inputs do vs := vs ++ [scalars.idxOf args[i]!]
        for i in c.recs do
          let some (_,v) := pool.find? (·.1 == args[i]!) | return []
          vs := vs ++ [v]
        let row := Discovery.Row.mk vs pre post
        if !rows[idx]!.contains row then rows := rows.modify idx (· ++ [row])
        if !children.any (·.2 == post-pre) && children.length < 4 then
          children := children ++ [(x,post-pre)]
  if children.length < 2 || rows.any List.isEmpty then return []
  return rows.toList.map fun rs =>
    ⟨(List.range (((rs.head?).map (·.args.length)).getD 0)).map (fun i => s!"v{i}"),rs⟩

private def renderPiece (m : Model) (plus : String) (xs : List String) : Discovery.Piece → String
  | .zero => m.z
  | .single i => xs[i]!
  | .add i j => op2 plus xs[i]! xs[j]!

/-- A generated fold is a closed safe definition obtained by applying the
    actual inductive recursor. Its branch equations must pass Lean by rfl.
    The archive includes the definition transitively with each helper. -/
private def installFold (m : Model) (ty : Name) (plus : String) (cs : List ShapeCase)
    (solutions : List Discovery.Piece) : TacticM (Option (String × List String)) := do
  if solutions.length != cs.length then return none
  let id ← mkAuxDeclName `synthesizedFold
  let f := id.toString
  let mut parts := []
  let mut equations := []
  for c in cs, p in solutions do
    let args := (List.range c.types.length).map fun i => s!"u{i}"
    let ih := c.recs.map fun i => s!"r{i}"
    let fields := c.inputs.map fun i => args[i]!
    let value := renderPiece m plus (fields ++ ih) p
    let binders := args ++ ih
    parts := parts ++ [if binders.isEmpty then value else s!"(fun {String.intercalate " " binders} => {value})"]
    let rhs := renderPiece m plus (fields ++ c.recs.map (fun i => app f args[i]!)) p
    let term := String.intercalate " " (c.ctor.toString :: args)
    let mut eq := s!"{f} ({term}) = {rhs}"
    for (x,t) in (args.zip c.types).reverse do eq := allN t x eq
    equations := equations ++ [eq]
  let body := s!"(@{ty}.rec (fun _ => {m.num}) {String.intercalate " " parts})"
  let .ok code := Parser.runParserCategory (← getEnv) `term body | throwError "invalid recursor"
  let τ ← mkArrow (mkConst ty) (mkConst m.num)
  let term ← withoutRecover <| Term.elabTermEnsuringType code τ
  Term.synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  if term.hasMVar || term.hasFVar || term.hasSorry then return none
  addDecl (.defnDecl {name:=id,levelParams:=[],type:=τ,value:=term,hints:=.regular 1,safety:=.safe})
  Discovery.log "sygus" "definition" [("name",toJson f),("body",toJson body),("equations",toJson equations)]
  let mut rules := []
  for eq in equations do
    let some n ← lemmaTry m "sygus.equation" eq ["intros; rfl","rfl"] | return none
    rules := rules ++ [n]
  return some (f,rules)

private def solveState (m : Model) (g : MVarId) (args : Array Expr) : TacticM Bool := do
  let #[enc,read,step,fast,num,plus] := args | return false
  if num != mkConst m.num || read == step then return false
  let some ty := (← inferType read).bindingDomain!.constName? | return false
  if ty == m.num || ty == m.dataTy || !args.all Expr.isConst then return false
  let left ← clean m.left m.defs
  let right ← clean m.right m.defs
  unless left == mkApp read (mkApp enc m.x) && right.isApp && right.appArg! == mkApp fast m.x do return false
  let some view := m.ops.find? (fun p => p.proj && right.isAppOf p.n) | return false
  let partners := (← fields m view.inputs.head!).filter (fun o => o.n != view.n && o.out == m.num)
  if partners.isEmpty then return false
  let op := plus.constName!.toString
  let cs ← foldCases m ty
  if cs.isEmpty || cs.length > 6 then return false
  let rows ← observations m ty read step cs
  if rows.isEmpty then
    Discovery.log "sygus" "unsuitableSamples" [("type",toJson ty.toString)]
    return false
  let ops := args.toList.map (·.constName!.toString)
  Discovery.log "sygus" "samples" [("operators",toJson ops),("rows",toJson (rows.map (·.rows)))]
  let some ps ← Discovery.synth rows ops (m.start + 15000) | return false
  let some (fn,eqs) ← installFold m ty op cs ps | return false
  let w := read.constName!.toString
  let i := step.constName!.toString
  let s := app i "x"
  let rs := m.defs ++ eqs ++ (← facts m ["boundary","successor","assoc","comm","rotate"])
  let prove := fun (tag stmt : String) (xs : List String) =>
    lemmaTry m ("sygus." ++ tag) (allN ty "x" stmt) [s!"intro x; induction x <;> {sm xs}"]
  let some pres ← prove "preservation" s!"{app fn s} = {app fn "x"}" rs | return false
  let some delta ← prove "difference" s!"{app w s} = {op2 op (app w "x") (app fn "x")}" (pres::rs) | return false
  let l := app w (app enc.constName!.toString "x")
  let state := app fast.constName!.toString "x"
  let a := app view.f state
  for p in partners do
    let b := app p.f state
    let total := app fn (app enc.constName!.toString "x")
    let statement := allN m.dataTy "x" s!"({l} = {a}) ∧ ({total} = {b})"
    let work := sm (pres::delta::rs)
    let plan ← indPlan m m.dataTy "" "induction" s!"constructor <;> {work}" true false
    let some n ← lemmaTry m "sygus.joint" statement [plan] | continue
    let x := (← ppExpr m.x).pretty
    if ← aim m g [s!"exact ({n} {x}).1",s!"{sm m.defs}; rw [({n} {x}).1]"] then
      Discovery.log "sygus" "closed" [("lemma",toJson n)]
      return true
  return false

private def synthesize (m : Model) (a : Laws) (goal : MVarId) : TacticM Bool := do
  if a.plus.isEmpty || !m.flow.active `state || !(← Discovery.active "sygus") then return false
  let profile := m.flow.facts ++ (← m.algebra.get)
  let reqs ← Discovery.requests profile `synthFold "sygus"
  for v in reqs.extract 0 4 do
    if !(a.plus.contains v.args[5]!.constName!.toString) then continue
    if ← tryCatchRuntimeEx (solveState m goal v.args) (fun e => do
        Discovery.log "sygus" "exception" [("detail",toJson (← e.toMessageData.toString))]
        return false) then return true
  return false

private def run (goal : MVarId) : TacticM Bool := do
  let (_,eqs) ← rulesFor (← goal.getType) #[]
  let flow ← Flow.analyze (← goal.getType) eqs
  if !flow.active `structural then return false
  let r ← Flow.drive flow goal
  if r.closed then return true
  -- Existing scalar tactics require first-order monomorphic constructors.
  -- Other carriers continue through the expression-based datatype queue.
  let m ← shape goal flow
  if m.num.isAnonymous then return false
  m.algebra.set r.algebra
  for n in r.bank do m.facts.modify (·.concat ("flow",n.toString))
  let a ← classify m
  laws m a
  if ← synthesize m a goal then return true
  tuples m a
  if flow.active `fold then observers m a
  if flow.active `accumulator || flow.active `state then thread m a
  let d ← reductions m a
  let x ← ppExpr m.x
  if ← aim m goal [sm d, s!"induction {x.pretty} <;> {sm d}"] then return true
  if flow.active `conditional && (← guards m a goal) then return true
  selectors m a
  if !a.plus.isEmpty then
    scalarExtras m a
    projected m a
    families m a
  if flow.active `state && (← pairs m a goal) then return true
  if ← nested m a goal then return true
  let more ← reductions m a
  aim m goal [sm more,s!"{sm more}; induction {x.pretty} <;> {sm more}",s!"induction {x.pretty} <;> {sm more}"]

/-- Eligible first-order observers must use a monomorphic datatype, as
determined from the goal and signature, without consulting benchmark labels. -/
def tryInvariant (g : MVarId) : TacticM Bool := g.withContext do
  let some (_,l,r) := (← g.getType).eq? | return false
  if !l.isApp || !r.isApp || !l.appArg!.isFVar then return false
  let some ty := (← inferType l.appArg!).constName? | return false
  let some (.inductInfo _) := (← getEnv).find? ty | return false
  let prior ← getGoals
  setGoals [g]
  let result ← tryCatchRuntimeEx (run g) fun e => do
    event "invariant" "exception" "" ((← e.toMessageData.toString).take 250).toString
    return false
  event "invariant" (if result then "closed" else "open")
  setGoals prior
  return result

end LeanHammerPlusPlus.AlgITP.Invariants
