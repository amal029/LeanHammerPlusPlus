import LeanHammerPlusPlus.AlgITP.Tower
import LeanHammerPlusPlus.Bridge

open Lean Meta Elab Command

namespace LeanHammerPlusPlus.AlgITP

structure LibraryEntry where
  lemma : Name
  origin : Name
  generalized : Bool
  deriving Inhabited

initialize libraryExt : SimplePersistentEnvExtension LibraryEntry (Array LibraryEntry) ←
  registerSimplePersistentEnvExtension {
    name := `algitpCheckedLibrary
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[]
    addEntryFn := Array.push }

elab "register_algitp_lemma " lemma:ident origin:ident form:ident : command => do
  let decl ← resolveGlobalConstNoOverload lemma
  let some (.thmInfo _) := (← getEnv).find? decl | throwError "expected a checked Lean theorem"
  modifyEnv (libraryExt.addEntry · ⟨decl, origin.getId, form.getId == `generalized⟩)

-- A tagged source must be present in the dependency closure. This only
-- selects candidates. Every premise is still matched to actual evidence.
private def visible (entry : LibraryEntry) (p : Tower.Profile) : Bool :=
  entry.origin == `unconditional || p.any (fun v => v.kind == entry.origin)

private partial def subterms (e : Expr) (seen : Array Expr := #[]) : Array Expr :=
  if seen.size >= 110 || seen.contains e then seen
  else
    let seen := if e.hasLooseBVars then seen else seen.push e
    e.getAppArgs.foldl (fun current arg => if arg == e then current else subterms arg current) seen

private def equality? (type : Expr) : Option (Expr × Expr) := do
  let #[_, left, right] := type.getAppArgs | none
  if type.isAppOf ``Eq then some (left, right) else none

private def matchLaw (candidate type : Expr) : MetaM (Option Expr) := do
  if ← isDefEq (← inferType candidate) type then return some candidate
  forallTelescopeReducing type fun binders body => do
    unless body.isAppOfArity ``Eq 3 do return none
    let alternatives := if binders.size == 2 then #[binders, #[binders[1]!, binders[0]!]]
      else #[binders]
    for args in alternatives do
      let saved ← Meta.saveState
      try
        let applied := mkAppN candidate args
        let flipped ← mkEqSymm applied
        if ← isDefEq (← inferType flipped) body then return some (← mkLambdaFVars binders flipped)
      catch _ => pure ()
      saved.restore
    return none

private partial def interpretations (locals : Array LocalDecl) (proof type : Expr)
    (used : Std.HashSet Expr) (fuel remaining : Nat) : MetaM (Array Expr) := do
  let .forallE name domain body _ ← whnf type | return #[proof]
  let label := name.toString
  if !(label.startsWith "ty_" || label.startsWith "op_" || label.startsWith "law_") then
    return #[proof]
  if fuel == 0 || remaining == 0 then return #[]
  let mut results := #[]
  for decl in locals do
    if results.size >= remaining then break
    let value := decl.toExpr
    let saved ← Meta.saveState
    let interpretation ← if label.startsWith "law_" then
      if ← isProp decl.type then matchLaw value domain else pure none
    else if !used.contains value && (← isDefEq decl.type domain) then
      pure (some value)
    else pure none
    if let some arg := interpretation then
      let occupied := if label.startsWith "law_" then used else used.insert arg
      let specialized ← interpretations locals (mkApp proof arg) (body.instantiate1 arg)
        occupied (fuel - 1) (remaining - results.size)
      for candidate in specialized do results := results.push (← instantiateMVars candidate)
    saved.restore
  return results

private def fitsSite (schema site : Expr) : MetaM Bool :=
  withoutModifyingState do isDefEq schema site

private def score (proof target : Expr) (sites : Array Expr) (conditional : Bool) : MetaM (Option Nat) :=
  withoutModifyingState do
    let (_, _, type) ← forallMetaTelescopeReducing (← inferType proof)
    let some (left, right) := equality? type | return none
    if !conditional && (← fitsSite type target) then return none
    let mut count := 0
    for site in sites do
      if (left.isApp && (← fitsSite left site)) || (right.isApp && (← fitsSite right site)) then
        count := count + 1
      if count >= 5 then break
    return if count == 0 then none else some count

/-- Interpret the sealed Lean theorems against the current operation types and checked local laws. -/
def retrieveLibrary (goal : MVarId) (profile : Tower.Profile) (deadline : Nat) : MetaM (Array Expr) :=
  goal.withContext do
    let env ← getEnv
    let entries := libraryExt.getState env
    if entries.isEmpty then return #[]
    let target ← goal.getType
    let locals ← localDeclarations
    let mut sites := subterms target
    for decl in locals do
      if ← isProp decl.type then sites := subterms decl.type sites
    let mut ranked : Array (Nat × Bool × Expr) := #[]
    for entry in entries do
      if (← IO.monoMsNow) >= deadline then break
      unless visible entry profile do continue
      let proof ← mkConstWithFreshMVarLevels entry.lemma
      let interpretations ← interpretations locals proof (← inferType proof) {} 24 12
      for candidate in interpretations do
        if let some hits ← score candidate target sites (entry.origin != `unconditional) then
          ranked := ranked.push (hits, entry.generalized, candidate)
    let ordered := ranked.qsort fun a b => a.1 > b.1 || (a.1 == b.1 && !a.2.1 && b.2.1)
    return (ordered.extract 0 20).map (·.2.2)

end LeanHammerPlusPlus.AlgITP
