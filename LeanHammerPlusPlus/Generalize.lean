import Lean
import LeanHammerPlusPlus.Projection

namespace LeanHammerPlusPlus

/-- A dependency-ordered sequence of binders. Later types may depend on earlier values. -/
inductive Telescope : Type (u + 1) where
  | nil
  | cons (α : Sort u) (rest : α → Telescope)

def Telescope.Args : Telescope.{u} → Sort (max 1 u)
  | .nil => PUnit
  | .cons α rest => PSigma fun x : α => (rest x).Args

/-- The executable operation that turns local assumptions into universal binders. -/
def Telescope.generalize : (scope : Telescope.{u}) → (scope.Args → Prop) → Prop
  | .nil, goal => goal PUnit.unit
  | .cons _ rest, goal => ∀ x, (rest x).generalize (fun args => goal ⟨x, args⟩)

theorem Telescope.specialize (scope : Telescope.{u}) (goal : scope.Args → Prop)
    (arguments : scope.Args) : scope.generalize goal → goal arguments := by
  induction scope with
  | nil => cases arguments; exact id
  | cons α rest ih =>
    obtain ⟨x, tail⟩ := arguments
    intro proof
    exact ih x (fun args => goal ⟨x, args⟩) tail (proof x)

theorem Telescope.generalize_iff (scope : Telescope.{u}) (goal : scope.Args → Prop) :
    scope.generalize goal ↔ ∀ arguments, goal arguments := by
  constructor
  · exact fun h arguments => scope.specialize goal arguments h
  · induction scope with
    | nil => exact fun h => h PUnit.unit
    | cons α rest ih =>
      exact fun h x => ih x (fun args => goal ⟨x, args⟩) (fun args => h ⟨x, args⟩)

/-- A helper stays conditional on every premise passed to its instance. -/
theorem conditionalSpecialize {α : Sort u} {premise conclusion : α → Prop}
    (generalized : ∀ x, premise x → conclusion x) (x : α) (given : premise x) :
    conclusion x :=
  generalized x given

open Lean Meta

structure Schema where
  type : Expr
  arguments : Array Expr

/-- Abstract the gap and all dependencies of its selected support before proof search. -/
def abstractGap (gap : Expr) (support : Array Expr := #[]) : MetaM Schema := do
  let gap ← instantiateMVars gap
  unless !gap.hasMVar && (← isProp gap) do
    throwError "expected a proposition with resolved metavariables"
  let locals := (← getLCtx).decls.toArray.filterMap id
  let indices := (List.range locals.size).foldl
    (fun map i => map.insert locals[i]!.fvarId i) ({} : Std.HashMap FVarId Nat)
  let uses := fun (e : Expr) => (Lean.collectFVars {} e).fvarSet.toArray
  let mut roots := uses gap
  for term in support do
    roots := roots ++ uses term
  let mut edges := []
  for i in [:locals.size] do
    let decl := locals[i]!
    let dependencies := uses decl.type ++ (decl.value?.map uses).getD #[]
    for dependency in dependencies do
      if let some j := indices[dependency]? then edges := (i, j) :: edges
  let some closure := Projection.closeSupport edges (roots.filterMap (indices[·]?)).toList |
    throwError "could not close the generalization over local dependencies"
  let keep : Std.HashSet Nat := Std.HashSet.ofList closure.retained
  let binders := locals.filterMap fun decl =>
    if let some i := indices[decl.fvarId]? then
      if keep.contains i then some decl.toExpr else none
    else none
  let type ← instantiateMVars (← mkForallFVars binders gap (usedOnly := false)
    (generalizeNondepLet := false))
  unless !type.hasFVar && !type.hasMVar do throwError "generalization left an unbound dependency"
  let arguments := binders.filter fun term =>
    !(locals.any fun decl => decl.fvarId == term.fvarId! && decl.value?.isSome)
  -- Instantiate the proposed telescope before allocating a proof goal.
  let recovered ← withLocalDeclD `helper_check type fun helper => inferType (mkAppN helper arguments)
  unless ← withoutModifyingState (isDefEq recovered gap) do
    throwError "generalization did not recover the original gap"
  pure ⟨type, arguments⟩

def Schema.instantiate (schema : Schema) (proof : Expr) (gap : Expr) : MetaM Expr := do
  let instanceProof := mkAppN proof schema.arguments
  unless ← isDefEq (← inferType instanceProof) gap do
    throwError "specialized helper has a different type from its recorded gap"
  pure instanceProof

end LeanHammerPlusPlus
