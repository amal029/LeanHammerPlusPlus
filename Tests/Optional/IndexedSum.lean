import Examples.Optional.IndexedSum
import Tests.Showcase

/-! Read the synthesized function from the finished proof. Its name depends
    on search order. Neither the function nor these statements are inputs. -/
namespace IndexedSumTests
open Lean Meta Elab Command ScopeOpt6ec0ef6819ae3ade

private def emptySum (sum : D4 → D2) : Prop :=
  ∀ u, sum (.c7 u) = .c3
private def consSum (sum : D4 → D2) : Prop :=
  ∀ i v rest, sum (.c8 i v rest) = f0 v (sum rest)
private def shiftSum (sum : D4 → D2) : Prop :=
  ∀ ys, sum (f1 ys) = sum ys
private def shiftWeight (sum : D4 → D2) : Prop :=
  ∀ ys, f7 (f1 ys) = f0 (f7 ys) (sum ys)
private def invariant (sum : D4 → D2) : Prop :=
  ∀ xs, f7 (f3 xs) = f11 (f13 xs) ∧ sum (f3 xs) = f12 (f13 xs)

run_cmd liftTermElabM do
  let .thmInfo th ← getConstInfo ``indexed_sum | throwError "Missing theorem"
  let mut names := th.value.getUsedConstants
  for n in th.value.getUsedConstants do
    if (``indexed_sum).isPrefixOf n then
      names := names ++ (← getConstInfo n).type.getUsedConstants
  let some fold := names.find? (·.toString.contains ".synthesizedFold")
    | throwError "No synthesized fold in the indexed sum proof"
  ShowcaseTests.checkUses ``indexed_sum
    #[``emptySum, ``consSum, ``shiftSum, ``shiftWeight, ``invariant] #[mkConst fold]
  for ax in ← collectAxioms ``indexed_sum do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
end IndexedSumTests
