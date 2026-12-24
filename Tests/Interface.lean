import LeanHammerPlusPlus

namespace Interface

example (xs ys : List α) :
    (xs ++ ys).reverse = ys.reverse ++ xs.reverse := by hammer++
example (n : Nat) : 0 + n = n := by hammer++?
example (hammer : List Nat) : hammer ++ [] = hammer := by hammer++
example (P Q : Prop) : P ∧ Q → Q ∧ P := by
  hammer++_step
  hammer++_step
  · exact ‹P ∧ Q›.2
  · exact ‹P ∧ Q›.1
example (P Q : Prop) (p : P) (q : Q) : P ∧ Q := by
  constructor
  · hammer++
  · exact q
example (P Q : Prop) (p : P) (q : Q) : Q ∧ P := by
  constructor <;> hammer++
example (P Q : Prop) (h : P ↔ Q) (p : P) : Q := by hammer++
example (P : Prop) : P → P := by
  hammer++_step
  hammer++_step
example : True := by
  fail_if_success have : False := by hammer++
  trivial
example (n : Nat) : n = n := by
  fail_if_success have : n + 1 = n := by hammer++
  rfl
example : True := by
  fail_if_success have : Nat := by hammer++
  trivial
example (P : Prop) : P → P := by
  fail_if_success set_option hammerPlusPlus.timeoutMs 0 in hammer++
  intro h
  exact h
end Interface
