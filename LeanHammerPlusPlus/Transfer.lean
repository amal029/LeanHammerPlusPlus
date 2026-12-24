import LeanHammerPlusPlus.Memory
import LeanHammerPlusPlus.InductiveCore

open Lean Meta
namespace LeanHammerPlusPlus.Memory
open AlgITP

private structure Selection where
  terms : Array Expr
  laws : Array Expr
  semantic : Bool := false

-- Instantiation is driven by the current carrier and the terms of checked
-- views. The type of each next parameter depends on the preceding assignment.
private partial def bindOps (p : Expr) (s : Selection) (taken : Array Expr)
    (fuel : Nat) (stop : Nat) : MetaM (Array (Expr × Option Expr)) := do
  if fuel == 0 || (← IO.monoMsNow) >= stop then return #[]
  let .forallE n dom _ _ ← inferType p | return #[(p,none)]
  let key := n.toString
  if key.startsWith "law_" then
    for h in s.laws do
      if ← isDefEq (← inferType h) dom then return ← bindOps (mkApp p h) s taken (fuel-1) stop
    if s.semantic && !dom.hasFVar then
      let (hits,bad) ← Semantic.testLaw dom
      if bad then
        Semantic.traceS "algebraCounterexample" [("law",toJson (← ppExpr dom).pretty),("matches",toJson hits)]
        return #[]
      if let some h ← Semantic.proveSmall dom then
        return ← bindOps (mkApp p h) s taken (fuel-1) stop
    return #[(p,some dom)]
  if !(key.startsWith "ty_" || key.startsWith "op_") then
    if taken.size < 2 then return #[]
    return #[(p,none)]
  let mut out := #[]
  for term in s.terms do
    if !s.semantic && taken.contains term then continue
    if ← isDefEq (← inferType term) dom then
      out := out ++ (← bindOps (mkApp p term) s (taken.push term) (fuel-1) stop)
      if out.size >= 8 then break
  return out

/-- No law is inferred merely from a recognized structure. A missing law
becomes a fresh closed induction candidate. Its dependants are reconsidered
on the next growth of the proof-carrying profile. -/
def algebra (views : Tower.Profile) : MetaM (Array Name × Array InductiveCore.Proposal) := do
  let some r := ext.getState (← getEnv) | return (#[],#[])
  let donors := (← r.get).imports.filter fun (_,e) => e.form == "algebra"
  if donors.isEmpty then return (#[],#[])
  let stop := (← IO.monoMsNow)+350
  let mut terms := #[]
  let mut laws := #[]
  for v in views do
    if let some h := v.evidence then
      laws := laws.push h
      let op := v.args[0]!
      let t ← inferType op
      if t.isForall && !terms.contains t.bindingDomain! then terms := terms.push t.bindingDomain!
      for x in v.args do
        if !terms.contains x then terms := terms.push x
  let semantic := (← r.get).semantic
  if semantic then
    let mut table := #[]
    for x in terms do
      let ty ← inferType x
      if !x.hasFVar && !ty.hasFVar then
        table := table.push (Store.Symbol.mk x (Store.clean ty) "" "operator")
    let mut extra := #[]
    for term in table do
      if extra.size >= 8 then break
      for alt in ← Semantic.derivedTerms term.type table do
        if !terms.contains alt && !extra.contains alt then extra := extra.push alt
    terms := terms ++ extra.extract 0 8
    Semantic.traceS "algebraViews" [("checked",toJson laws.size),("derivedTerms",toJson (min 8 extra.size))]
  let mut names := #[]
  let mut gaps := #[]
  for (n,e) in donors do
    if (← IO.monoMsNow) >= stop || names.size >= 6 then break
    unless (← getEnv).contains n do continue
    try
      let plans ← bindOps (← mkConstWithFreshMVarLevels n) ⟨terms,laws,semantic⟩ #[] 28 stop
      for (p,gap) in plans do
        let t := gap.getD (← inferType p)
        let schema ← abstractGap t
        let k := (if gap.isSome then "need-" else "bound-") ++ toString (hash schema.type)
        if (← r.get).actions.contains k then continue
        if gap.isSome then
          if gaps.size >= 6 then continue
          gaps := gaps.push ⟨schema.type,"required algebra law",1⟩
          event "missingLaw" [("row",toJson e),("claim",toJson (← ppExpr schema.type).pretty)]
        else
          let closed ← mkLambdaFVars schema.arguments p
          let name ← admit r {e with form:="laws"} closed
          names := names.push name
          event "interpreted" [("name",toJson name.toString),("row",toJson e),
            ("dependencies",toJson (closed.getUsedConstants.map Name.toString))]
        r.modify fun st => {st with actions:=st.actions.insert k}
    catch ex =>
      event "unmatched" [("name",toJson n.toString),("reason",toJson ((← ex.toMessageData.toString).take 160).toString)]
  return (names,gaps)
end LeanHammerPlusPlus.Memory
