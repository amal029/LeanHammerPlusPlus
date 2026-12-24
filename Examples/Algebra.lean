import LeanHammerPlusPlus

/-! Reason from the laws of a local binary operation. The carrier and
    operation have no typeclass instances. -/

namespace AlgebraExamples

theorem interchange {α : Type} (op : α → α → α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (comm : ∀ a b, op a b = op b a) (a b c d : α) :
    op (op a b) (op c d) = op (op a c) (op b d) := by
  hammer++

end AlgebraExamples
