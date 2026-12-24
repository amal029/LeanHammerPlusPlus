import LeanHammerPlusPlus

namespace Standalone

-- Run the graph with the interactive shortcuts disabled.
set_option hammerPlusPlus.quick false
set_option trace.hammerPlusPlus true

theorem interchange {α : Type} (op : α → α → α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (comm : ∀ a b, op a b = op b a) (a b c d : α) :
    op (op a b) (op c d) = op (op a c) (op b d) := by
  hammer++?

inductive Tree where
  | leaf : Nat → Tree
  | node : Tree → Tree → Tree

def flipTree : Tree → Tree
  | .leaf x => .leaf x
  | .node l r => .node (flipTree r) (flipTree l)

theorem flipTwice (t : Tree) : flipTree (flipTree t) = t := by
  hammer++?

theorem witness (n : Nat) : ∃ m : Nat, m > n := by
  hammer++?

theorem implication (P Q : Prop) (p : P) (f : P → Q) : Q := by
  hammer++

#print axioms interchange
#print axioms flipTwice
#print axioms witness
#print axioms implication

end Standalone
