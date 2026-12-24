import LeanHammerPlusPlus
import Examples.Inputs.G7

/-! A tree has weighted leaves and either two or three children at a branch.
    Reversing the children at every branch preserves the accumulated weight.
    The input file defines its own unary addition and supplies no theorems. -/

namespace TwoThree

set_option maxHeartbeats 8000000 in
set_option hammerPlusPlus.timeoutMs 120000 in
theorem flip_accumulate (v : Count) (t : Tree) :
    accumulate (flipTree t) v = plus v (weight t) := by
  hammer++

end TwoThree
