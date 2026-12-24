import LeanHammerPlusPlus

/-! Start with the three commands. In a Lean editor, move the cursor to
    the end of each line to see what remains. -/

namespace GettingStarted

theorem reverseAppend (xs ys : List α) :
    (xs ++ ys).reverse = ys.reverse ++ xs.reverse := by
  hammer++

-- Click the suggestion to replace the search with a proof term.
theorem successorExists (n : Nat) : ∃ m : Nat, m > n := by
  hammer++?

-- The first step exposes Q and P as separate goals.
theorem swapPair (P Q : Prop) (p : P) (q : Q) : Q ∧ P := by
  hammer++_step
  · exact q
  · hammer++

end GettingStarted
