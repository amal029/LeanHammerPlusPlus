import LeanHammerPlusPlus.AlgITP.Persistent
import LeanHammerPlusPlus.InductiveCore

open Lean Meta
namespace LeanHammerPlusPlus.Semantic
open AlgITP Store
set_option maxRecDepth 16000
set_option maxHeartbeats 0

def enabled : BaseIO Bool := do return (← IO.getEnv "HAMMERPP_SEMANTIC") == some "1"

def traceS (stage : String) (fields : List (String × Json)) : MetaM Unit := do
  logSearchEvent <| Json.mkObj [("phase",toJson "semantic"),("status",toJson stage),
    ("gap",toJson ""),("detail",toJson (Json.mkObj fields).compress),("ms",toJson (← IO.monoMsNow))]

-- Examples can refute a proposed interpretation. Nothing returned here is a proof.
def testLaw (t : Expr) : MetaM (Nat × Bool) := withoutModifyingState do
  let mut matches' := 0
  for trial in [:8] do
    let mut body := t
    for j in [:10] do
      let .forallE _ dom rest _ := body | break
      let some a ← InductiveCore.sample dom ((trial / 2^(j%3))+2*trial+j) 2 | break
      body := rest.instantiate1 a
    unless body.isAppOfArity ``Eq 3 && !body.hasFVar && !body.hasMVar do break
    let l := body.getAppArgs[1]!
    let r := body.getAppArgs[2]!
    if ← InductiveCore.constructorConflict l r 7 then return (matches',true)
    if ← isDefEq l r then matches' := matches'+1
  return (matches',false)

private def finiteData (ty : Expr) : MetaM Bool := do
  let some k := ty.getAppFn.constName? | return false
  let some (.inductInfo ind) := (← getEnv).find? k | return false
  if ind.ctors.length > 4 || ind.numIndices != 0 || ind.ctors.isEmpty then return false
  for n in ind.ctors do
    let .ctorInfo ci ← getConstInfo n | return false
    if ci.numFields != 0 then return false
  return true

-- Includes derived eliminators, e.g. induction with a base and a toggle on a
-- two-element carrier. The cases and applications construct a Lean proof term.
private partial def discharge (g : MVarId) (fuel : Nat) : MetaM Unit := g.withContext do
  if ← g.isAssigned then return
  if ← tryCommit (do g.assumption; return true) then return
  if ← tryCommit (do g.refl; return true) then return
  if fuel == 0 then throwError "missing premise"
  let t ← g.getType
  for d in ← localDeclarations do
    if !(← isProp d.type) || !d.type.isForall then continue
    let dom := d.type.bindingDomain!
    if ← finiteData dom then
      let .inductInfo ind ← getConstInfo dom.getAppFn.constName! | continue
      for c in ind.ctors do
        let arg := mkAppN (mkConst c dom.getAppFn.constLevels!) dom.getAppArgs
        if ← tryCommit (do
          let children ← g.apply (mkApp d.toExpr arg)
          for h in children do discharge h (fuel-1)
          return true) then return
    if ← tryCommit (do
      let children ← g.apply d.toExpr
      for h in children do discharge h (fuel-1)
      return true) then return
  for d in (← localDeclarations).reverse do
    if !t.containsFVar d.fvarId || !(← finiteData d.type) then continue
    for child in ← g.cases d.fvarId do discharge child.mvarId (fuel-1)
    return
  throwError "no closed proof"
where
  tryCommit (act : MetaM Bool) : MetaM Bool := do
    let s ← saveState
    try act catch _ => s.restore; return false

def proveSmall (t : Expr) : MetaM (Option Expr) := withoutModifyingState do
  try
    let p ← mkFreshExprMVar t
    let (_,g) ← p.mvarId!.intros
    discharge g 3
    let v ← instantiateMVars p
    if v.hasMVar || v.hasSorry || v.hasFVar then return none
    checkWithKernel v
    return some v
  catch _ => return none

structure Interpretation where
  term : Expr
  needs : Array Expr
  args : Array String
  derived : Nat
  evidence : Nat
  score : Nat
  deriving Inhabited

-- S3. Typed grammar with reuse of an operation in multiple slots, opposite
-- operations, sections at constants and compositions of unary functions.
def derivedTerms (dom : Expr) (symbols : Array Symbol) : MetaM (Array Expr) := do
  let .forallE _ a b _ := dom | return #[]
  if b.hasLooseBVars || !a.isConst then return #[]
  let unary ← mkArrow a a
  let binary ← mkArrow a unary
  if dom != unary && dom != binary then return #[]
  let vals := (symbols.filter fun s => s.type == a).map (·.term)
  let us := (symbols.filter fun s => s.type == unary).map (·.term)
  let bs := (symbols.filter fun s => s.type == binary).map (·.term)
  let mut out := #[]
  for op in bs.extract 0 4 do
    if dom == binary then
      out := out.push (mkLambda `x .default a (mkLambda `y .default a (mkApp2 op (mkBVar 0) (mkBVar 1))))
    else
      for c in vals.extract 0 3 do
        out := out.push (mkApp op c)
        out := out.push (mkLambda `x .default a (mkApp2 op (mkBVar 0) c))
  if dom == unary then
    for u in us.extract 0 3 do
      for v in us.extract 0 3 do
        out := out.push (mkLambda `x .default a (mkApp u (mkApp v (mkBVar 0))))
  return out

private def short (t : Expr) : MetaM String := do
  if let some n := t.constName? then return n.toString
  return ((← ppExpr t).pretty.take 220).toString

-- S2-S4. Only admit an application with all laws supplied, or a *conditional*
-- proof abstracted over its outstanding laws. No placeholders escape search.
partial def search (head : Expr) (slots : Array Slot) (symbols : Array Symbol)
    (target : Expr) (label : String) (stop : Nat) : MetaM (Array Interpretation) := do
  let results ← IO.mkRef (#[] : Array Interpretation)
  let visits ← IO.mkRef 0
  let bad ← IO.mkRef 0
  let goalKeys := target.getUsedConstants
  let shape := target.getForallBody
  let rec loop (p ty : Expr) (j : Nat) (args : Array String) (missing : Array Expr)
      (derived evidence : Nat) : MetaM Unit := do
    if (← visits.get) >= 170 || (← results.get).size >= 16 || (← IO.monoMsNow) >= stop then return
    visits.modify (·+1)
    if j == slots.size then
      let statement ← mkForallFVars missing ty
      let v ← mkLambdaFVars missing p
      if v.hasFVar || v.hasMVar || statement.hasFVar || statement.hasMVar then return
      let keys := ty.getUsedConstants
      let hits := (keys.filter fun k => goalKeys.contains k && k != ``Eq).size
      let ops := keys.filter fun k => k.toString.startsWith "Scope" && k.getString!.startsWith "f"
      let useful := (ops.filter goalKeys.contains).size
      if hits == 0 then return
      let score := 12*hits+24*useful+min 8 evidence + (if missing.isEmpty then 24 else 0) +
        (if clean shape == clean ty.getForallBody then 120 else 0)
      let needs ← missing.mapM inferType
      if needs.any (·.hasFVar) then return
      results.modify (·.push ⟨v,needs,args,derived,evidence,score⟩)
      return
    let .forallE _ dom body _ := ty | return
    let slot := slots[j]!
    if slot.role == "law" || slot.role == "recursor" then
      for s in symbols do
        if s.role != slot.role then continue
        if s.type == clean dom || (← isDefEq s.type dom) then
          loop (mkApp p s.term) (body.instantiate1 s.term) (j+1) (args.push (← short s.term)) missing derived evidence
          return
      unless ← isProp dom do return
      let (count,conflict) ← testLaw dom
      if conflict then
        bad.modify (·+1)
        if (← bad.get) <= 3 then
          traceS "counterexample" [("packet",toJson label),("law",toJson (← short dom)),("args",toJson args),("matches",toJson count)]
        return
      if let some proof ← proveSmall dom then
        loop (mkApp p proof) (body.instantiate1 proof) (j+1) (args.push ("proved " ++ (← short dom))) missing (derived+1) (evidence+count)
      else if missing.size < 2 && slot.role == "law" && !dom.hasFVar then
        withLocalDeclD `required dom fun h => do
          loop (mkApp p h) (body.instantiate1 h) (j+1) (args.push ("need " ++ (← short dom))) (missing.push h) derived (evidence+count)
      return
    let choices := symbols.filter fun s =>
      (s.role == slot.role || (["constructor","operator"].contains s.role && ["constructor","operator"].contains slot.role)) &&
      s.type == clean dom
    let choices := (choices.toList.mergeSort fun u v =>
      (if goalKeys.contains u.term.constName! then 2 else 0) + (if u.role == slot.role then 1 else 0) >=
      (if goalKeys.contains v.term.constName! then 2 else 0) + (if v.role == slot.role then 1 else 0)).toArray
    for s in choices.extract 0 10 do
      loop (mkApp p s.term) (body.instantiate1 s.term) (j+1) (args.push (← short s.term)) missing
        (derived + if s.role == slot.role then 0 else 1) evidence
    if ["constructor","operator"].contains slot.role && derived < 2 then
      for op in (← derivedTerms (clean dom) symbols).extract 0 8 do
        loop (mkApp p op) (body.instantiate1 op) (j+1) (args.push (← short op)) missing (derived+1) evidence
  loop head (← inferType head) 0 #[] #[] 0 0
  let answers := (← results.get).toList.mergeSort (fun a b => a.score >= b.score)
  traceS "matched" [("packet",toJson label),("visits",toJson (← visits.get)),("conflicts",toJson (← bad.get)),
    ("answers",toJson answers.length),("cutoff",toJson (decide ((← IO.monoMsNow) >= stop)))]
  return answers.toArray

end LeanHammerPlusPlus.Semantic
