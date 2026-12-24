import Examples.TwoThree
import Examples.TailReverse

/-! Check the types of dependencies actually reached from the two headline
    proof terms. These expectations are elaborated after both proofs. -/
namespace ShowcaseTests
open Lean Meta Elab Command

def checkUses (target : Name) (wanted : Array Name) (args : Array Expr := #[]) : MetaM Unit := do
  let mut remaining := wanted
  let mut todo := #[target]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let .thmInfo th ← getConstInfo n | continue
    if n != target then
      for w in remaining do
        if ← isDefEq th.type (mkAppN (mkConst w) args) then
          remaining := remaining.erase w
    let deps := th.value.getUsedConstants
    todo := todo ++ deps.filter (fun k => target.isPrefixOf k)
  unless remaining.isEmpty do
    throwError "Missing helper statements in {target}: {remaining}"

section
open TwoThree
private def accumulator : Prop := ∀ x a, accumulate x a = plus (weight x) a
private def unit : Prop := ∀ x, plus x .zero = x
private def step : Prop := ∀ x y, plus x (.succ y) = .succ (plus x y)
private def assoc : Prop := ∀ x y z, plus (plus x y) z = plus x (plus y z)
private def comm : Prop := ∀ x y, plus x y = plus y x
run_cmd liftTermElabM do
  checkUses ``flip_accumulate #[``accumulator, ``unit, ``step, ``assoc, ``comm]
end

section
open Tail
private def suffix : Prop := ∀ xs acc, revAcc xs acc = join (rev xs) acc
private def empty : Prop := ∀ xs, join xs .empty = xs
private def joinAssoc : Prop := ∀ x y z, join (join x y) z = join x (join y z)
run_cmd liftTermElabM do
  checkUses ``tail_reverse #[``suffix, ``empty, ``joinAssoc]
end
end ShowcaseTests
