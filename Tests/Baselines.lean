import Examples

/-! These individual tactics, with their default arguments, must leave work
    for the planner on these inputs. This is a regression test, not a timing
    benchmark or a comparison against user-written induction scripts. -/

namespace Baselines
open Branches

example (t : Tree) : mirror (mirror t) = t := by
  fail_if_success (simp <;> done)
  fail_if_success (grind <;> done)
  fail_if_success (omega <;> done)
  hammer++

example (t : Tree) : leftmost (mirror t) = rightmost t := by
  fail_if_success (simp <;> done)
  fail_if_success (grind <;> done)
  fail_if_success (omega <;> done)
  hammer++

open Chain
example (xs : Spine) : rev (rev xs) = xs := by
  fail_if_success (simp <;> done)
  fail_if_success (grind <;> done)
  fail_if_success (omega <;> done)
  hammer++

end Baselines
