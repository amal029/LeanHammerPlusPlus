import LeanHammerPlusPlus

/-! A recursive definition introduced in the same file as its first proof. -/

namespace Branches

inductive Tree where
  | leaf : Nat → Tree
  | node : Tree → Tree → Tree

def mirror : Tree → Tree
  | .leaf x => .leaf x
  | .node l r => .node (mirror r) (mirror l)

theorem mirrorTwice (t : Tree) : mirror (mirror t) = t := by
  hammer++?

-- To inspect the induction hypotheses, stop after one step instead.
theorem mirrorByHand (t : Tree) : mirror (mirror t) = t := by
  hammer++_step
  · rfl
  · simp_all [mirror]

end Branches
