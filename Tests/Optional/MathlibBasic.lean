import Mathlib.Algebra.Group.Basic
import LeanHammerPlusPlus
example {G : Type} [Group G] (a : G) : a * a⁻¹ = 1 := by hammer++?
theorem swap {G : Type} [CommMonoid G] (a b c : G) :
    (a * b) * c = a * (c * b) := by hammer++
