import LeanHammerPlusPlus.Planner.Closure
import LeanHammerPlusPlus.Planner.Frontier

/-!
Symbolic saturation. The planner propagates families of minimal supports,
without enumerating the powerset of the admissible universe. A family [] says
there is no known route. The family [∅] says there is a proof from facts alone.
-/
namespace LeanHammerPlusPlus.Planner

variable {n : Nat} {R : Graph n} {F U S : Mask n} {g : Node n}

abbrev Table (n : Nat) := Node n → Family n

/-- Hypothetical candidates are singleton *requirements*. They are never
    treated as proved unless a proof is supplied separately. -/
def seeds (F U : Mask n) (i : Node n) : Family n :=
  if i ∈ F then [∅] else if i ∈ U then [{i}] else []

/-- An empty list of children needs no helper. -/
def premises (t : Table n) : List (Node n) → Family n
  | [] => [∅]
  | i :: rest => combine (t i) (premises t rest)

def alternatives (R : Graph n) (t : Table n) (i : Node n) : Family n :=
  R.flatMap fun r => if r.parent = i then premises t r.children else []

def extend (R : Graph n) (t : Table n) : Table n :=
  tabulate fun i => minimize (t i ++ alternatives R t i)

def fronts (R : Graph n) (F U : Mask n) : Nat → Table n
  | 0 => seeds F U
  | k+1 => extend R (fronts R F U k)

/-- Compute all minimal sets of additional helpers for goal g. The graph
    is fixed for this computation. Different goals may share the same table. -/
def needs (R : Graph n) (F U : Mask n) (g : Node n) : Family n :=
  fronts R F U n g

theorem needs_antichain (R : Graph n) (F U : Mask n) (g : Node n) :
    Antichain (needs R F U g) := by
  have aux (k : Nat) : Antichain (fronts R F U k g) := by
    cases k with
    | zero =>
      simp only [fronts, seeds]
      split
      · exact List.pairwise_singleton _ _
      · split
        · exact List.pairwise_singleton _ _
        · exact .nil
    | succ k =>
      simp only [fronts, extend, tabulate_apply]
      exact minimize_antichain _
  exact aux n

private theorem covers_seeds :
    Covers (seeds F U g) S ↔ g ∈ F ∪ (U ∩ S) := by
  by_cases hf : g ∈ F
  · simp [Covers, seeds, hf]
  · by_cases hu : g ∈ U <;> simp [Covers, seeds, hf, hu]

private theorem covers_premises {t : Table n} (cs : List (Node n)) :
    Covers (premises t cs) S ↔ ∀ i ∈ cs, Covers (t i) S := by
  induction cs with
  | nil => simp [premises, Covers]
  | cons i cs ih => simp [premises, ih]

private theorem covers_alternatives {t : Table n} :
    Covers (alternatives R t g) S ↔
      ∃ r ∈ R, r.parent = g ∧ ∀ i ∈ r.children, Covers (t i) S := by
  constructor
  · rintro ⟨a, ha, le⟩
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp ha
    by_cases h : r.parent = g
    · rw [ite_eq_left h] at hm
      exact ⟨r, hr, h, (covers_premises _).mp ⟨a, hm, le⟩⟩
    · simp [h] at hm
  · rintro ⟨r, hr, h, hcs⟩
    obtain ⟨a, ha, le⟩ := (covers_premises _).mpr hcs
    exact ⟨a, List.mem_flatMap.mpr ⟨r, hr, by rw [ite_eq_left h]; exact ha⟩, le⟩

private theorem covers_extend {t : Table n} :
    Covers (extend R t g) S ↔ Covers (t g) S ∨
      ∃ r ∈ R, r.parent = g ∧ ∀ i ∈ r.children, Covers (t i) S := by
  rw [extend, tabulate_apply, covers_minimize, ← covers_alternatives]
  constructor
  · rintro ⟨a, ha, le⟩
    exact (List.mem_append.mp ha).elim
      (fun h => .inl ⟨a, h, le⟩) (fun h => .inr ⟨a, h, le⟩)
  · rintro (⟨a, ha, le⟩ | ⟨a, ha, le⟩)
    · exact ⟨a, List.mem_append.mpr (.inl ha), le⟩
    · exact ⟨a, List.mem_append.mpr (.inr ha), le⟩

/-- Evaluating each symbolic layer under arbitrary available candidates agrees
    with the Boolean layer. Only candidates in U can be used as assumptions. -/
theorem covers_fronts (k : Nat) :
    Covers (fronts R F U k g) S ↔ g ∈ layers R (F ∪ (U ∩ S)) k := by
  induction k generalizing g with
  | zero => exact covers_seeds
  | succ k ih =>
    simp only [fronts, layers, covers_extend, mem_advance, ih]

theorem covers_needs :
    Covers (needs R F U g) S ↔ Derives R (F ∪ (U ∩ S)) g :=
  (covers_fronts n).trans mem_closure

/-- Every returned requirement is admissible, even if U overlaps F. -/
theorem needs_admissible {M : Mask n} (hm : M ∈ needs R F U g) : M ⊆ U := by
  have h := covers_needs.mp (covers_of_mem hm)
  have hc : Covers (needs R F U g) (U ∩ M) := by
    rw [covers_needs, Mask.inter_eq_right (Mask.inter_left U M)]
    exact h
  obtain ⟨a, ha, le⟩ := hc
  have e := (needs_antichain R F U g).eq_of_subset ha hm
    (Mask.trans le (Mask.inter_right U M))
  exact e ▸ Mask.trans le (Mask.inter_left U M)

end LeanHammerPlusPlus.Planner
