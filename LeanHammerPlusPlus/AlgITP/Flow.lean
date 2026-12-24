import LeanHammerPlusPlus.Unified
import LeanHammerPlusPlus.AlgITP.Discovery
import LeanHammerPlusPlus.AlgITP.Equality
import LeanHammerPlusPlus.AlgITP.Tower
import LeanHammerPlusPlus.InductiveCore

open Lean Meta Elab Tactic
namespace LeanHammerPlusPlus.AlgITP.Flow
open InductiveCore

/- Facts about equations are scheduling hints. None inhabit a Lean proposition.
   In particular combines, identity candidates and observers are not laws. -/
structure Model where
  facts : Tower.Profile := #[]
  ops : Array Operation := #[]
  majors : Array (Name × Nat) := #[]
  equations : Array Name := #[]
  deriving Inhabited

def emit (tag : String) (fields : List (String × Json)) : MetaM Unit := do
  logSearchEvent (Json.mkObj [("phase",toJson "hierarchy"),("status",toJson tag),
    ("gap",toJson ""),("detail",(toJson (Json.mkObj fields).compress)),("ms",toJson (← IO.monoMsNow))])

private def insert (xs : Tower.Profile) (k : Name) (args : Array Expr) : Tower.Profile :=
  if Tower.has xs k args then xs else xs.push ⟨k,args,none⟩

def Model.active (m : Model) (k : Name) := m.facts.any (·.kind == k)
def Model.views (m : Model) (k : Name) := m.facts.filter (·.kind == k)

/-- Join on the fully applied carrier and partially applied operation. -/
def plugins : List Tower.Plugin := [
  ⟨⟨`structural,[0,1]⟩,[⟨`descends,[0,1]⟩,⟨`recursiveType,[1]⟩],[]⟩,
  ⟨⟨`fold,[0,1,2]⟩,[⟨`structural,[0,1]⟩,⟨`unary,[0,1,2]⟩],[]⟩,
  ⟨⟨`accumulator,[0,1,2]⟩,[⟨`structural,[0,1]⟩,⟨`threaded,[0,2]⟩],[]⟩,
  ⟨⟨`lawRequest,[1]⟩,[⟨`combines,[0,1]⟩,⟨`binary,[1,2]⟩],[]⟩,
  ⟨⟨`fusion,[0,1,2]⟩,[⟨`feeds,[0,1]⟩,⟨`fold,[0,3,4]⟩,⟨`fold,[1,4,5]⟩,⟨`fold,[2,3,5]⟩],[]⟩,
  ⟨⟨`hom,[0,1,2]⟩,[⟨`fusion,[3,0,4]⟩,⟨`combines,[3,1]⟩,⟨`combines,[4,2]⟩,
    ⟨`binary,[1,5]⟩,⟨`binary,[2,6]⟩,⟨`unary,[0,5,6]⟩],[]⟩,
  ⟨⟨`state,[0,1]⟩,[⟨`returns,[0,1]⟩,⟨`product,[1]⟩,⟨`structural,[0,2]⟩],[]⟩,
  ⟨⟨`conditional,[0]⟩,[⟨`selects,[0,1]⟩,⟨`finitePair,[1]⟩],[]⟩,
  ⟨⟨`preservation,[0]⟩,[⟨`returns,[0,1]⟩,⟨`finitePair,[1]⟩,⟨`structural,[0,2]⟩],[]⟩]

private partial def apps (e : Expr) : Array Expr :=
  if e.isApp then e.getAppArgs.foldl (fun acc a => acc ++ apps a) #[e] else #[]

private def types (ops : Array Operation) : MetaM Tower.Profile := do
  let mut seen := #[]
  let mut facts := #[]
  for op in ops do
    for t in op.inputs.push op.output do
      if seen.contains t then continue
      seen := seen.push t
      let .const n us := t.getAppFn | continue
      let some (.inductInfo i) := (← getEnv).find? n | continue
      let mut rows := #[]
      let mut widths := #[]
      for c in i.ctors do
        let head := mkAppN (mkConst c us) (t.getAppArgs.extract 0 i.numParams)
        let (width,slots) ← forallTelescope (← inferType head) fun xs _ => do
          let mut slots := #[]
          for x in xs, j in [:xs.size] do
            if i.all.contains ((← inferType x).getAppFn.constName?.getD .anonymous) then
              slots := slots.push j
          return (xs.size,slots)
        widths := widths.push width
        rows := rows.push (Json.mkObj [("name",toJson c.toString),("fields",toJson width),
          ("recursive",toJson slots)])
      if i.isRec then facts := insert facts `recursiveType #[t]
      if widths == #[0,0] then facts := insert facts `finitePair #[t]
      if !i.isRec && widths.size == 1 && widths[0]! >= 2 then facts := insert facts `product #[t]
      emit "datatype" [("type",toJson (← ppExpr t).pretty),("parameters",toJson i.numParams),
        ("indices",toJson i.numIndices),("mutual",toJson (i.all.map Name.toString)),("constructors",toJson rows)]
  return facts

private def opName (o : Operation) := o.term.getAppFn.constName!
private def find? (ops : Array Operation) (n : Name) := ops.find? (fun o => opName o == n)
private def lastArgs (e : Expr) (n : Nat) := e.getAppArgs.extract (e.getAppNumArgs-n) e.getAppNumArgs

/-- Observe actual calls, keeping constructor descent separate from a changed
    non-recursive parameter. Inline only exact unary forwarding wrappers. -/
def analyze (target : Expr) (eqs : Array Name) : MetaM Model := do
  let mut ops ← operations target
  let mut rows := #[]
  for eq in eqs do
    let some n ← forallTelescope (← getConstInfo eq).type fun _ e =>
      pure (e.eq?.bind fun (_,l,_) => l.getAppFn.constName?) | continue
    rows := rows.push (n,eq)
    if (find? ops n).isNone then
      if let some o ← signatureOperation? n then ops := ops.push o
  let mut facts ← types ops
  let mut majors := #[]
  let mut aliases : Array (Name × Name) := #[]
  let mut links : Array (Name × Name) := #[]
  for o in ops do
    facts := insert facts `returns #[o.term,o.output]
    match o.inputs with
    | #[a] => facts := insert facts `unary #[o.term,a,o.output]
    | #[a,b] =>
      if a == b && a == o.output then facts := insert facts `binary #[o.term,a]
    | #[a,b,c] =>
      if b == c && b == o.output then facts := insert facts `selects #[o.term,a]
    | _ => pure ()
  for (n,eq) in rows do
    let some op := find? ops n | continue
    let (fs,ms,als,ls) ← forallTelescope (← getConstInfo eq).type fun _ body => do
      let some (_,lhs,rhs) := body.eq? | return (facts,majors,aliases,links)
      let args := lastArgs lhs op.inputs.size
      let mut fs := facts
      let mut ms := majors
      let mut als := aliases
      let mut ls := links
      let mut changed := #[]
      let mut smaller := #[]
      let mut calls := #[]
      if args.size == 1 && args[0]!.isFVar && rhs.isApp && rhs.appArg! == args[0]! then
        if let some fn := rhs.getAppFn.constName? then
          if (find? ops fn).any (·.inputs.size == 1) && fn != n then als := als.push (n,fn)
      for t in apps rhs do
        let some callee := t.getAppFn.constName? | continue
        let some other := find? ops callee | continue
        let actual := lastArgs t other.inputs.size
        calls := calls.push callee.toString
        if callee == n then
          for a in args, b in actual, j in [:op.inputs.size] do
            if a == b then continue
            if a.isApp && a.getAppArgs.contains b && b.isFVar then
              fs := insert fs `descends #[op.term,op.inputs[j]!]
              if !ms.contains (n,j) then ms := ms.push (n,j)
              smaller := smaller.push j
            else if a.isFVar then
              changed := changed.push j
              if op.inputs[j]! == op.output then
                fs := insert fs `threaded #[op.term,op.output]
                fs := insert fs (if j == 0 then `stateFirst else `stateLast) #[op.term]
        if other.inputs.size == 2 && callee != n && actual.any (fun a => a.isAppOf n) then
          fs := insert fs `combines #[op.term,other.term]
        if other.inputs.size == 1 && t.appArg!.isApp then
          if let some inner := t.appArg!.getAppFn.constName? then ls := ls.push (inner,callee)
      emit "equation" [("operator",toJson n.toString),("equation",toJson eq.toString),
        ("calls",toJson calls),("smaller",toJson smaller),("changed",toJson changed)]
      return (fs,ms,als,ls)
    facts := fs
    majors := ms
    aliases := als
    links := ls
  for t in apps target do
    if t.appArg!.isApp then
      if let some a := t.appArg!.getAppFn.constName? then
        if let some b := t.getAppFn.constName? then links := links.push (a,b)
  let resolve := fun (n : Name) => Id.run do
    let mut k := n
    for _ in [:aliases.size] do
      let some (_,next) := aliases.find? (·.1 == k) | break
      k := next
    return k
  for (a,b) in links do
    let some x := find? ops (resolve a) | continue
    let some y := find? ops (resolve b) | continue
    if x.term != y.term then facts := insert facts `feeds #[x.term,y.term]
  let all := Tower.close facts plugins
  emit "activation" [("views",← Tower.describe all),("equations",toJson eqs.size)]
  return ⟨all,ops,majors,eqs⟩

end LeanHammerPlusPlus.AlgITP.Flow

namespace LeanHammerPlusPlus.AlgITP.Flow
open InductiveCore

/-- Dependency keys are operation expressions, including their type arguments. -/
structure Job where
  p : Proposal
  depends : Array Expr
instance : Inhabited Job := ⟨⟨⟨default,"",0⟩,#[]⟩⟩

private def add (jobs : Array Job) (tag : String) (left right : Expr)
    (depends : Array Expr := #[]) : MetaM (Array Job) := do
  if jobs.size >= 42 || left == right then return jobs
  unless ← isDefEq (← inferType left) (← inferType right) do return jobs
  let t := (← abstractGap (← mkEq left right)).type
  if jobs.any (·.p.type == t) then return jobs
  return jobs.push ⟨⟨t,"flow." ++ tag,0⟩,depends⟩

def jobs (m : Model) : MetaM (Array Job) := do
  let mut out := #[]
  -- Only request algebra for operations that actually combine recursive results.
  for v in (m.views `lawRequest).extract 0 5 do
    let #[op] := v.args | continue
    let some b := (m.views `binary).find? (·.args[0]! == op) | continue
    let ty := b.args[1]!
    out ← withLocalDeclD `x ty fun x => do
      let mut acc := out
      for c in (← nullaryConstructors ty).extract 0 2 do
        acc ← add acc "unitL" (mkApp2 op c x) x
        acc ← add acc "unitR" (mkApp2 op x c) x
      withLocalDeclD `y ty fun y => withLocalDeclD `z ty fun z => do
        let f := mkApp2 op
        add acc "assoc" (f (f x y) z) (f x (f y z))
  for v in m.views `hom do
    let #[h,mul,plus] := v.args | continue
    let ty := (← inferType h).bindingDomain!
    out ← withLocalDeclD `x ty fun x => withLocalDeclD `y ty fun y =>
      add out "hom" (mkApp h (mkApp2 mul x y)) (mkApp2 plus (mkApp h x) (mkApp h y)) #[plus,mul]
  for v in m.views `accumulator do
    let #[step,src,dst] := v.args | continue
    for h in m.views `fold do
      let #[spec,t,u] := h.args | continue
      if t != src || u != dst then continue
      for b in m.views `binary do
        let #[op,ty] := b.args | continue
        if ty != dst || op == step || !Tower.has m.facts `combines #[spec,op] then continue
        out ← withLocalDeclD `x src fun x => withLocalDeclD `a ty fun a => do
          let l := if Tower.has m.facts `stateFirst #[step] then mkApp2 step a x else mkApp2 step x a
          let r := mkApp spec x
          let jobs ← add out "accumulator" l (mkApp2 op r a) #[op]
          add jobs "reverseAccumulator" l (mkApp2 op a r) #[op]
  for v in m.views `fusion do
    let #[f,h,k] := v.args | continue
    if f == k || h == k then continue
    out ← withLocalDeclD `x (← inferType f).bindingDomain! fun x =>
      add out "fusion" (mkApp h (mkApp f x)) (mkApp k x) #[f,h,k]
  return out

/-- Read a concrete constructor transition of a composed fold. Reduce the
    other side on that same constructor. The oracle sees only child results,
    their two induction hypotheses and the shape of the resulting expression.
    On return abstract away the children and normalize forwarding operations. -/
private def abductions (m : Model) (stop : Nat) : MetaM (Array Job) := do
  let requests ← Discovery.requests m.facts `abductFusion "abduction"
  if requests.isEmpty then return #[]
  let mut simpRules : SimpTheorems := {}
  for eq in m.equations do simpRules ← simpRules.addConst eq
  let ctx ← Simp.mkContext {maxSteps:=500,failIfUnchanged:=false} #[simpRules] (← getSimpCongrTheorems)
  let mut out := #[]
  for req in requests.extract 0 8 do
    let #[f,h,k,join] := req.args | continue
    if f == k || h == k then continue
    let ty := (← inferType h).bindingDomain!
    for eq in m.equations do
      if (← IO.monoMsNow) >= stop then return out
      let some (shape,combine) ← forallTelescope (← getConstInfo eq).type fun _ body => do
        let some (_,lhs,rhs) := body.eq? | return none
        if lhs.getAppFn != f.getAppFn || rhs.getAppFn != join.getAppFn || rhs.getAppNumArgs < 2 then return none
        let #[u,v] := lastArgs rhs 2 | return none
        if u.getAppFn != f.getAppFn || v.getAppFn != f.getAppFn || !u.isApp || !v.isApp then return none
        unless ← isDefEq (← inferType lhs.appArg!) (← inferType k).bindingDomain! do return none
        let residual := (← simp (mkApp k lhs.appArg!) ctx).1.expr
        let a := mkApp k u.appArg!
        let b := mkApp k v.appArg!
        if residual == a then return some ("l",none)
        if residual == b then return some ("r",none)
        let #[p,q] := lastArgs residual 2 | return none
        let some bin := (m.views `binary).find? (fun w => w.args[0]!.getAppFn == residual.getAppFn) | return none
        if p == a && q == b then return some ("(op l r)",some bin.args[0]!)
        if p == b && q == a then return some ("(op r l)",some bin.args[0]!)
        return none | continue
      let ops ← req.args.toList.mapM fun t => do return (← ppExpr t).pretty
      let some side ← Discovery.abduct shape ops stop | continue
      out ← withLocalDeclD `x ty fun x => withLocalDeclD `y ty fun y => do
        let t := (← simp (mkApp2 join x y) ctx).1.expr
        let a := mkApp h x
        let b := mkApp h y
        let rhs ← match side,combine with
          | 0,_ => pure a
          | 1,_ => pure b
          | 2,some op => pure (mkApp2 op a b)
          | 3,some op => pure (mkApp2 op b a)
          | _,_ => return out
        Discovery.log "abduction" "decoded" [("branch",toJson shape),("choice",toJson side),
          ("candidate",toJson (← ppExpr (← mkEq (mkApp h t) rhs)).pretty)]
        add out "abduction" (mkApp h t) rhs #[join]
  return out

def rank (m : Model) (goal : MVarId) (xs : Array (LocalDecl × Bool)) :
    MetaM (Array (LocalDecl × Bool)) := goal.withContext do
  let mut focuses := #[]
  for t in apps (← goal.getType) do
    let some n := t.getAppFn.constName? | continue
    for (k,i) in m.majors do
      if k != n then continue
      let some o := find? m.ops n | continue
      if let some x := (lastArgs t o.inputs.size)[i]? then
        if x.isFVar then focuses := focuses.push x.fvarId!
  let (primary,rest) := xs.partition fun (d,_) => focuses.contains d.fvarId
  return primary ++ rest

/-- Evidence is collected only from checked constants. Specialize leading
    carrier parameters in this goal's context, never assume a candidate. -/
def register (profile : Tower.Profile) (n : Name) : MetaM Tower.Profile := withoutModifyingState do
  let mut h ← mkConstWithFreshMVarLevels n
  for _ in [:4] do
    let .forallE _ dom _ _ ← inferType h | break
    if !dom.isSort then break
    let some d ← (← localDeclarations).findM? (fun d => do
      if !d.type.isSort then return false
      isDefEq d.type dom) | return profile
    h := mkApp h d.toExpr
  h ← instantiateMVars h
  if h.hasMVar then return profile
  let some v ← Tower.readLaw h | return profile
  if Tower.has profile v.kind v.args then return profile
  let next := Tower.close (profile.push v)
  emit "checkedLaw" [("name",toJson n.toString),("views",← Tower.describe (next.extract profile.size next.size))]
  return next

private def reduce (g : MVarId) (rules : SimpTheorems) : MetaM Unit := g.withContext do
  let ctx ← Simp.mkContext {maxSteps := 500, failIfUnchanged := false} #[rules] (← getSimpCongrTheorems)
  let (some child,_) ← simpAll g ctx | return
  child.refl

/-- Budgeted direct induction attempt with generalization over the inputs
    which change across recursive calls. Failed paths roll back completely. -/
private def prove (m : Model) (g : MVarId) (bank : Array Name) (deadline : Nat) :
    TacticM Bool := do
  let mut rules : SimpTheorems := {}
  -- Preserve the head of a proved composition rule. Expanding a forwarding
  -- definition first can erase the redex (including argument permutations).
  let mut keep := #[]
  for n in bank do
    let t := (← getConstInfo n).type
    let h ← forallTelescope t fun _ body => do
      let some (_,l,_) := body.eq? | return none
      if !l.isApp || !l.appArg!.isApp then return none
      let some inner := l.appArg!.getAppFn.constName? | return none
      if (m.views `hom).any (fun v => v.args[0]!.getAppFn == l.getAppFn && v.args[1]!.getAppFn == l.appArg!.getAppFn) then
        return some inner
      return none
    if let some key := h then keep := keep.push key
  for eq in m.equations ++ bank do
    if keep.any (fun k => k.isPrefixOf eq) then continue
    try rules ← rules.addConst eq catch _ => pure ()
  let initial ← Tactic.saveState
  let (_,body) ← g.intros
  let choices ← rank m body (← inductionChoices body)
  for i in [:1 + min choices.size 3] do
    if (← IO.monoMsNow) >= deadline then break
    let saved ← Tactic.saveState
    let ok ← tryCatchRuntimeEx (do
      let start ← IO.getNumHeartbeats
      withTheReader Core.Context (fun c => {c with initHeartbeats := start, maxHeartbeats := 2400000}) do
        if i == 0 then reduce body rules
        else
          let (d,recurs) := choices[i-1]!
          let children ← try split body d recurs true catch _ => split body d recurs false
          for child in children do
            let (_,c) ← child.intros
            reduce c rules
        let term ← instantiateMVars (mkMVar g)
        return !term.hasMVar && !term.hasSorry) (fun e => do
          emit "branch" [("position",toJson i),("reason",toJson ((← e.toMessageData.toString).take 300).toString)]
          return false)
    if ok then return true
    saved.restore
  initial.restore
  return false

structure Result where
  closed : Bool := false
  bank : Array Name := #[]
  algebra : Tower.Profile := #[]
  deriving Inhabited

private def establish (m : Model) (j : Job) (bank : Array Name) (deadline : Nat) :
    TacticM (Option Name) := do
  let t := j.p.type
  let saved ← Tactic.saveState
  let made ← tryCatchRuntimeEx (do
    if ← try sampledConflict t catch _ => pure false then
      emit "refuted" [("origin",toJson j.p.origin),("type",toJson (← ppExpr t).pretty)]
      return none
    let hole ← mkFreshExprMVarAt {} {} t .syntheticOpaque
    if !(← ProofGraph.useReady hole.mvarId! "flow") && !(← prove m hole.mvarId! bank deadline) then return none
    let proof ← instantiateMVars hole
    if proof.hasMVar || proof.hasFVar || proof.hasSorry then return none
    let n ← mkAuxDeclName `lhHelperFlow
    let levels := ((Lean.collectLevelParams {} t).collect proof).params.toList
    addDecl (.thmDecl {name:=n,levelParams:=levels,type:=t,value:=proof})
    archiveHelper n
    emit "published" [("name",toJson n.toString),("origin",toJson j.p.origin),
      ("type",toJson (← ppExpr t).pretty),("used",toJson ((proof.getUsedConstants.filter bank.contains).map Name.toString))]
    return some n) (fun e => do
      emit "exception" [("error",toJson (← e.toMessageData.toString))]
      return none)
  if made.isNone then saved.restore
  return made

/-- Wake blocked jobs only when a checked dependency changes. The order
    prefers a checked semigroup for a homomorphism, without requiring one. -/
def drive (m : Model) (g : MVarId) (initial : Array Name := #[]) : TacticM Result := g.withContext do
  let stop ← ProofGraph.Global.deadline ((← IO.monoMsNow)+3600)
  let root := (← abstractGap (← g.getType)).type
  let ordinary ← jobs m
  let extra ← tryCatchRuntimeEx (abductions m stop) fun e => do
    Discovery.log "abduction" "exception" [("detail",toJson (← e.toMessageData.toString))]
    return #[]
  let mut pending := (extra ++ ordinary.filter (fun j => !extra.any (·.p.type == j.p.type))).filter (·.p.type != root)
  let mut r : Result := {bank := initial}
  for n in initial do r := {r with algebra := ← register r.algebra n}
  if pending.isEmpty then return r
  for j in pending do
    ProofGraph.proposal j.p.type j.p.origin 0
    emit "proposed" [("origin",toJson j.p.origin),("type",toJson (← ppExpr j.p.type).pretty)]
  if ← prove m g initial stop then
    emit "closed" [("via",toJson "structural")]
    return {r with closed:=true}
  let mut waiting : Array Job := #[]
  let mut attempts : Std.HashMap Expr Nat := {}
  for _ in [:48] do
    if pending.isEmpty || (← IO.monoMsNow) >= stop then break
    let promoted := pending.findIdx fun j =>
      j.depends.any fun op => Tower.has r.algebra `semigroup #[op]
    let ready := if promoted < pending.size then promoted else pending.findIdx (·.depends.isEmpty)
    let i := if ready < pending.size then ready else 0
    let j := pending[i]!
    pending := pending.eraseIdx! i
    let count := attempts.getD j.p.type 0
    attempts := attempts.insert j.p.type (count+1)
    emit "attempt" [("origin",toJson j.p.origin),("attempt",toJson (count+1)),
      ("ready",toJson (decide (ready < pending.size+1))),("bank",toJson r.bank.size)]
    let some n ← establish m j r.bank stop | do
      if count == 0 && !j.depends.isEmpty then waiting := waiting.push j
      continue
    r := {r with bank:=r.bank.push n, algebra:=← register r.algebra n}
    let touched := j.p.type.getUsedConstants
    let (wake,rest) := waiting.partition fun k =>
      k.depends.any fun op => op.getAppFn.constName?.any touched.contains
    waiting := rest
    pending := pending ++ wake
    if !wake.isEmpty then emit "retry" [("cause",toJson n.toString),("count",toJson wake.size)]
    if !j.depends.isEmpty && (← prove m g r.bank stop) then
      emit "closed" [("via",toJson j.p.origin)]
      return {r with closed:=true}
  if r.bank.size > initial.size && (← prove m g r.bank stop) then
    emit "closed" [("via",toJson "bank")]
    return {r with closed:=true}
  return r

end LeanHammerPlusPlus.AlgITP.Flow
