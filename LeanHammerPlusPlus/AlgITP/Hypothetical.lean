import LeanHammerPlusPlus.InductiveCore

open Lean Meta

namespace LeanHammerPlusPlus.AlgITP.Hypothetical

/-- A partial hit closed at least one branch with the local hypothesis.
    Only a complete result can carry a proof, of P → Q, never of Q alone. -/
structure Hit where
  via : String := "none"
  used : Nat := 0
  branches : Nat := 0
  implication : Option Expr := none
  deriving Inhabited

def rulesFor (names : Array Name) : MetaM SimpTheorems := do
  let mut rules : SimpTheorems := {}
  for n in names do
    try rules ← rules.addConst n catch _ => pure ()
  return rules

private def closeBranch (goal : MVarId) (rules : SimpTheorems) (h : FVarId) :
    MetaM (Bool × Bool) := do
  let (_, g) ← goal.intros
  g.withContext do
    let mut r := rules
    for d in ← localDeclarations do
      if ← isProp d.type then
        try r ← r.add (.fvar d.fvarId) #[] d.toExpr catch _ => pure ()
    let ctx ← Simp.mkContext {maxSteps := 150} #[r] (← getSimpCongrTheorems)
    let (openGoal, _) ← simpTarget g ctx
    if let some child := openGoal then
      try child.refl catch _ => return (false,false)
    let result ← instantiateMVars (mkMVar goal)
    if result.hasMVar || result.hasSorry then return (false,false)
    return (true, result.containsFVar h)

/-- The entire experiment runs on fresh metavariables. No declarations, tactic
    dispatch, exchange messages or updates to the planner are allowed here. -/
def probe (premise target : Expr) (rules : SimpTheorems) (stop : Nat) (splits := 2) :
    MetaM Hit := withoutModifyingState do
  if premise == target || premise.hasFVar || premise.hasMVar || target.hasMVar then return {}
  let arrow ← mkArrow premise target
  let hole ← mkFreshExprSyntheticOpaqueMVar arrow
  let (h, root) ← hole.mvarId!.intro1P
  let (_, g) ← root.intros
  let mut best : Hit := {}
  let mut options : Array (Option (LocalDecl × Bool)) := #[none]
  if splits > 0 then
    for pair in (← InductiveCore.inductionChoices g).extract 0 splits do
      options := options.push (some pair)
  for choice in options do
    if (← IO.monoMsNow) >= stop then break
    let hit ← withoutModifyingState do
      let mut via := "simp"
      let mut children := [g]
      if let some (major,recursor) := choice then
        via := (if recursor then "induct " else "cases ") ++ major.userName.toString
        children ← try InductiveCore.split g major recursor recursor
          catch _ => InductiveCore.split g major recursor false
      let mut used := 0
      let mut closed := 0
      for child in children do
        if (← IO.monoMsNow) >= stop then break
        let (ok, relies) ← closeBranch child rules h
        if ok then closed := closed + 1
        if relies then used := used + 1
      if used == 0 then return ({} : Hit)
      if closed == children.length then
        let proof ← instantiateMVars hole
        if !proof.hasMVar && !proof.hasSorry && !proof.containsFVar h then
          check proof
          if ← isDefEq (← inferType proof) arrow then
            return {via, used, branches := children.length, implication := some proof}
      return {via, used, branches := children.length}
    if hit.implication.isSome then return hit
    if hit.used > best.used then best := hit
  return best

/-- Discharge a hypothetical step using the actual checked declaration.
    The caller must still submit the resulting value to ordinary proof checking. -/
def discharge (proof : Expr) (name : Name) (expected : Expr) : MetaM Expr := do
  let term ← instantiateMVars (mkApp proof (← mkConstWithFreshMVarLevels name))
  check term
  unless ← isDefEq (← inferType term) expected do throwError "incorrect hypothetical result"
  let term ← instantiateMVars term
  if term.hasMVar || term.hasSorry then throwError "unresolved hypothetical result"
  return term

end LeanHammerPlusPlus.AlgITP.Hypothetical
