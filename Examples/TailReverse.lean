import LeanHammerPlusPlus
import Examples.Inputs.G5

/-! An accumulator that starts empty changes in every recursive call.
    The planner can generalize the initial empty argument to an arbitrary suffix. -/

namespace Tail

set_option maxHeartbeats 8000000 in
set_option hammerPlusPlus.timeoutMs 120000 in
theorem tail_reverse (xs : Spine) :
    revAcc xs .empty = rev xs := by
  hammer++

end Tail
