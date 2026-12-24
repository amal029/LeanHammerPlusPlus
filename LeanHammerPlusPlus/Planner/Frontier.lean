import LeanHammerPlusPlus.Planner.Foundation

/-! A frontier represents an upward-closed family by its inclusion minima.
No weight, cardinality or ranking heuristic can discard an incomparable route. -/
namespace LeanHammerPlusPlus.Planner

abbrev Family (n : Nat) := List (Mask n)

variable {n : Nat} {xs ys : Family n} {a b S : Mask n}

/-- One of the alternatives can be supported by the available helpers. -/
def Covers (xs : Family n) (S : Mask n) : Prop := ∃ a ∈ xs, a ⊆ S

def Antichain (xs : Family n) : Prop :=
  xs.Pairwise (fun a b => ¬ a ⊆ b ∧ ¬ b ⊆ a)

theorem Antichain.nodup (h : Antichain xs) : xs.Nodup := by
  change xs.Pairwise (· ≠ ·)
  apply List.Pairwise.imp _ h
  intro a b hab eq
  subst b
  exact hab.1 (Mask.subset_refl _)

theorem Antichain.eq_of_subset (h : Antichain xs)
    (ha : a ∈ xs) (hb : b ∈ xs) (le : a ⊆ b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with he | ha₁ <;> rcases List.mem_cons.mp hb with hf | hb₁
    · exact he.trans hf.symm
    · subst a
      exact ((head _ hb₁).1 le).elim
    · subst b
      exact ((head _ ha₁).2 le).elim
    · exact ih tail ha₁ hb₁

/-- Insert one support, dropping supersets and avoiding duplicates. -/
def offer (a : Mask n) (xs : Family n) : Family n :=
  if xs.any (fun b => decide (b ⊆ a)) then xs
  else a :: xs.filter (fun b => decide (¬ a ⊆ b))

theorem offer_antichain (a : Mask n) (h : Antichain xs) : Antichain (offer a xs) := by
  unfold offer
  split
  · exact h
  · rename_i none
    apply List.pairwise_cons.mpr
    refine ⟨?_, List.Pairwise.filter _ h⟩
    intro b hb
    obtain ⟨hmem, hn⟩ := List.mem_filter.mp hb
    exact ⟨of_decide_eq_true hn, fun hba =>
      none (List.any_eq_true.mpr ⟨b, hmem, decide_eq_true hba⟩)⟩

theorem covers_offer : Covers (offer a xs) S ↔ a ⊆ S ∨ Covers xs S := by
  unfold offer
  split
  · rename_i hit
    obtain ⟨b, hb, le⟩ := List.any_eq_true.mp hit
    exact ⟨Or.inr, fun h => h.elim
      (fun sub => ⟨b, hb, Mask.trans (of_decide_eq_true le) sub⟩) id⟩
  · constructor
    · rintro ⟨b, hb, sub⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .inl sub
      · exact .inr ⟨b, (List.mem_filter.mp hb).1, sub⟩
    · rintro (sub | ⟨b, hb, sub⟩)
      · exact ⟨a, .head _, sub⟩
      · by_cases le : a ⊆ b
        · exact ⟨a, .head _, Mask.trans le sub⟩
        · exact ⟨b, .tail _ (List.mem_filter.mpr ⟨hb, decide_eq_true le⟩), sub⟩

/-- Remove duplicates and all proper supersets. -/
def minimize : Family n → Family n
  | [] => []
  | a :: xs => offer a (minimize xs)

theorem minimize_antichain (xs : Family n) : Antichain (minimize xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact offer_antichain _ ih

@[simp] theorem covers_minimize : Covers (minimize xs) S ↔ Covers xs S := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [minimize, covers_offer, ih]
    simp [Covers]

theorem mem_minimize (h : a ∈ minimize xs) : a ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [minimize, offer] at h
    split at h
    · exact .tail _ (ih h)
    · rcases List.mem_cons.mp h with rfl | ht
      · exact .head _
      · exact .tail _ (ih (List.mem_filter.mp ht).1)

theorem covers_of_mem (ha : a ∈ xs) : Covers xs a := ⟨a, ha, Mask.subset_refl _⟩

/-- In an antichain the semantics uniquely determine the representation
    up to permutation, including the cases [] and [∅]. -/
theorem antichain_perm (hx : Antichain xs) (hy : Antichain ys)
    (same : ∀ S, Covers xs S ↔ Covers ys S) : xs.Perm ys := by
  have incl : ∀ {p q : Family n}, Antichain p →
      (∀ S, Covers p S ↔ Covers q S) → ∀ a ∈ p, a ∈ q := by
    intro p q hp eq a ha
    obtain ⟨b, hb, le⟩ := (eq a).mp (covers_of_mem ha)
    obtain ⟨c, hc, le'⟩ := (eq b).mpr (covers_of_mem hb)
    have e := hp.eq_of_subset hc ha (Mask.trans le' le)
    have eb := Mask.antisymm le (e ▸ le' : a ⊆ b)
    exact eb ▸ hb
  exact (List.perm_ext_iff_of_nodup hx.nodup hy.nodup).mpr fun a =>
    ⟨incl hx same a, incl hy (fun s => (same s).symm) a⟩

/-- All premises of a refinement must be met. A shared helper is paid for once. -/
def combine (xs ys : Family n) : Family n :=
  minimize (xs.flatMap fun x => ys.map fun y => x ∪ y)

@[simp] theorem covers_combine : Covers (combine xs ys) S ↔ Covers xs S ∧ Covers ys S := by
  rw [combine, covers_minimize]
  constructor
  · rintro ⟨a, ha, le⟩
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact ⟨⟨x, hx, (Mask.union_subset.mp le).1⟩, ⟨y, hy, (Mask.union_subset.mp le).2⟩⟩
  · rintro ⟨⟨x, hx, lx⟩, ⟨y, hy, ly⟩⟩
    exact ⟨x ∪ y, List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩,
      Mask.union_subset.mpr ⟨lx, ly⟩⟩

end LeanHammerPlusPlus.Planner
