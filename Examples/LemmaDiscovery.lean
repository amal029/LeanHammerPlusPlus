import LeanHammerPlusPlus

/-! Reverse a custom sequence. No helper lemmas are passed to the tactic. -/

set_option maxHeartbeats 2500000
set_option hammerPlusPlus.timeoutMs 30000

namespace Chain

inductive Spine where
  | empty : Spine
  | link : Nat → Spine → Spine
open Spine

def join : Spine → Spine → Spine
  | empty, ys => ys
  | link x xs, ys => link x (join xs ys)

def rev : Spine → Spine
  | empty => empty
  | link x xs => join (rev xs) (link x empty)

-- The inductive case needs a rule for reversing a join. The planner
-- discovers that rule from these definitions and uses it in the proof.
theorem rev_rev (xs : Spine) :
    rev (rev xs) = xs := by
  hammer++

end Chain
