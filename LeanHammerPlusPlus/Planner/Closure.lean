import LeanHammerPlusPlus.Planner.Foundation

/-! Boolean saturation for a *fixed* set of initial facts. The bound is the
number of nodes, independent of the number of hyperedges and cycles. -/
namespace LeanHammerPlusPlus.Planner

variable {n : Nat} {R : Graph n} {F : Mask n} {g : Node n}

/-- Materialize each layer once instead of recomputing its children on lookup. -/
def tabulate {α : Type} (f : Node n → α) : Node n → α :=
  let cells := Vector.ofFn f
  fun i => cells[i.val]

@[simp] theorem tabulate_apply {α : Type} (f : Node n → α) (i : Node n) :
    tabulate f i = f i := by simp [tabulate]

def advance (R : Graph n) (S : Mask n) : Mask n :=
  ⟨tabulate fun i => S.test i ||
    R.any (fun r => r.parent == i && r.children.all S.test)⟩

theorem mem_advance {S : Mask n} :
    g ∈ advance R S ↔ g ∈ S ∨
      ∃ r ∈ R, r.parent = g ∧ ∀ i ∈ r.children, i ∈ S := by
  change (advance R S).test g = true ↔ S.test g = true ∨
    ∃ r ∈ R, r.parent = g ∧ ∀ i ∈ r.children, S.test i = true
  simp only [advance, tabulate_apply, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true]

def layers (R : Graph n) (F : Mask n) : Nat → Mask n
  | 0 => F
  | k+1 => advance R (layers R F k)

def closure (R : Graph n) (F : Mask n) : Mask n := layers R F n

private theorem grows (R : Graph n) (S : Mask n) : S ⊆ advance R S :=
  fun _ h => mem_advance.mpr (.inl h)

private theorem filter_mono {a b : Mask n} (h : a ⊆ b) (l : List (Node n)) :
    (l.filter a.test).Sublist (l.filter b.test) := by
  induction l with
  | nil => exact .slnil
  | cons i l ih =>
    by_cases ha : a.test i = true
    · have hb : b.test i = true := h (i := i) ha
      simp only [List.filter_cons, ha, hb, ↓reduceIte]
      exact ih.cons_cons _
    · by_cases hb : b.test i = true
      · simp only [List.filter_cons, ha, hb, ↓reduceIte]
        exact ih.cons _
      · simp [ha, hb]
        exact ih

private theorem strict_growth {a b : Mask n} (h : a ⊆ b) (ne : a ≠ b) :
    a.toList.length < b.toList.length := by
  apply Nat.lt_of_not_ge
  intro le
  have e : a.toList = b.toList := (filter_mono h (List.finRange n)).eq_of_length_le le
  apply ne
  apply Mask.antisymm h
  intro i hi
  exact Mask.mem_toList.mp (e.symm ▸ (Mask.mem_toList.mpr hi) : i ∈ a.toList)

private theorem stable_or_growth (R : Graph n) (F : Mask n) (k : Nat) :
    layers R F k = layers R F (k+1) ∨ k < (layers R F (k+1)).toList.length := by
  induction k with
  | zero =>
    by_cases eq : F = advance R F
    · exact .inl eq
    · exact .inr (Nat.lt_of_le_of_lt (Nat.zero_le _) (strict_growth (grows R F) eq))
  | succ k ih =>
    rcases ih with eq | larger
    · exact .inl (congrArg (advance R) eq)
    · by_cases eq : layers R F (k+1) = layers R F (k+2)
      · exact .inl eq
      · exact .inr (Nat.lt_of_le_of_lt larger (strict_growth (grows R _) eq))

theorem closure_saturated (R : Graph n) (F : Mask n) :
    closure R F = advance R (closure R F) := by
  have bound : (layers R F (n+1)).toList.length ≤ n := by
    simpa only [Mask.toList, List.length_finRange] using
      List.length_filter_le (layers R F (n+1)).test (List.finRange n)
  exact (stable_or_growth R F n).resolve_right (Nat.not_lt_of_ge bound)

private theorem fact_in_layers (R : Graph n) (F : Mask n) (k : Nat) :
    F ⊆ layers R F k := by
  induction k with
  | zero => exact Mask.subset_refl F
  | succ k ih => exact Mask.trans ih (grows R _)

private theorem layers_sound (k : Nat) (h : g ∈ layers R F k) : Derives R F g := by
  induction k generalizing g with
  | zero => exact .fact h
  | succ k ih =>
    rcases mem_advance.mp h with old | ⟨r, hr, rfl, children⟩
    · exact ih old
    · exact .step r hr (fun i hi => ih (children i hi))

/-- The executable closure coincides with existence of a finite proof tree. -/
theorem mem_closure : g ∈ closure R F ↔ Derives R F g := by
  constructor
  · exact layers_sound n
  · intro d
    induction d with
    | fact h => exact fact_in_layers R F n h
    | step r hr _ ih =>
      rw [closure_saturated R F]
      exact mem_advance.mpr (.inr ⟨r, hr, rfl, ih⟩)

end LeanHammerPlusPlus.Planner
