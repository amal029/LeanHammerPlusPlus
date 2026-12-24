import LeanHammerPlusPlus.Planner.Saturation

/-!
# Group E. Minimal sufficient sets of helpers

R is the registered graph, F the checked facts, U the admissible candidates
and g the desired goal. All minimality and necessity claims are relative to
this graph, not to the set of all provable statements of Lean.
-/
namespace LeanHammerPlusPlus.Planner

variable {n : Nat} {R : Graph n} {F U M S B : Mask n} {g i : Node n}

/-- E1. Every returned support suffices for a finite derivation. -/
theorem e1_sufficiency (hm : M ∈ needs R F U g) : g ∈ closure R (F ∪ M) := by
  have h := covers_needs.mp (covers_of_mem hm)
  rw [Mask.inter_eq_right (needs_admissible hm)] at h
  exact mem_closure.mpr h

/-- E2. Every sufficient admissible set contains a returned support. -/
theorem e2_completeness (hs : S ⊆ U) (d : g ∈ closure R (F ∪ S)) :
    ∃ M ∈ needs R F U g, M ⊆ S := by
  apply covers_needs.mpr
  rw [Mask.inter_eq_right hs]
  exact mem_closure.mp d

/-- E3. Removing any nonempty part of a returned support breaks sufficiency. -/
theorem e3_minimality (hm : M ∈ needs R F U g) (lt : S ⊂ M) :
    g ∉ closure R (F ∪ S) := by
  intro d
  obtain ⟨a, ha, le⟩ := e2_completeness (Mask.trans lt.1 (needs_admissible hm)) d
  have eq := (needs_antichain R F U g).eq_of_subset ha hm (Mask.trans le lt.1)
  exact lt.2 (eq ▸ le)

/-- E4. Exact characterization of sufficiency, for every admissible S. -/
theorem e4_exact (hs : S ⊆ U) :
    g ∈ closure R (F ∪ S) ↔ ∃ M ∈ needs R F U g, M ⊆ S := by
  refine ⟨e2_completeness hs, ?_⟩
  rintro ⟨M, hm, le⟩
  apply mem_closure.mpr
  apply (mem_closure.mp (e1_sufficiency hm)).monotone
  intro j hj
  exact Mask.mem_union.mpr ((Mask.mem_union.mp hj).imp_right (fun h => le h))

/-- An independent specification of the entire family of returned sets. -/
theorem needs_iff_minimal :
    M ∈ needs R F U g ↔ M ⊆ U ∧ g ∈ closure R (F ∪ M) ∧
      ∀ S : Mask n, S ⊂ M → g ∉ closure R (F ∪ S) := by
  refine ⟨fun h => ⟨needs_admissible h, e1_sufficiency h, fun _ => e3_minimality h⟩, ?_⟩
  rintro ⟨hu, d, minimal⟩
  obtain ⟨a, ha, le⟩ := e2_completeness hu d
  have rev : M ⊆ a := by
    by_cases e : M ⊆ a
    · exact e
    · exact (minimal a ⟨le, e⟩ (e1_sufficiency ha)).elim
  exact Mask.antisymm le rev ▸ ha

/-- Turn a symbolic route into an actual proof once the graph has a checked
    interpretation and proofs of the facts and helpers have been supplied. -/
theorem proof_of_support (I : Interpretation R) (facts : I.Proves F)
    (hm : M ∈ needs R F U g) (helpers : I.Proves M) : (I.sequent g).Valid := by
  apply (mem_closure.mp (e1_sufficiency hm)).sound I
  intro j hj
  exact (Mask.mem_union.mp hj).elim (facts j) (helpers j)

/-- Reuse the old frontier after establishing some candidates. No graph search. -/
def update (xs : Family n) (B : Mask n) : Family n :=
  minimize (xs.map fun a => a \ B)

theorem covers_update {xs : Family n} :
    Covers (update xs B) S ↔ Covers xs (B ∪ S) := by
  rw [update, covers_minimize]
  constructor
  · rintro ⟨a, ha, sub⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    exact ⟨m, hm, Mask.diff_subset_iff.mp sub⟩
  · rintro ⟨m, hm, sub⟩
    exact ⟨m \ B, List.mem_map.mpr ⟨m, hm, rfl⟩, Mask.diff_subset_iff.mpr sub⟩

private theorem factor_new_facts (hb : B ⊆ U) :
    U ∩ (B ∪ S) = B ∪ (U ∩ S) := by
  apply Mask.antisymm
  · intro j hj
    obtain ⟨hu, h⟩ := Mask.mem_inter.mp hj
    exact Mask.mem_union.mpr ((Mask.mem_union.mp h).imp_right
      (fun hs => Mask.mem_inter.mpr ⟨hu, hs⟩))
  · intro j hj
    rcases Mask.mem_union.mp hj with h | h
    · exact Mask.mem_inter.mpr ⟨hb h, Mask.mem_union.mpr (.inl h)⟩
    · obtain ⟨hu, hs⟩ := Mask.mem_inter.mp h
      exact Mask.mem_inter.mpr ⟨hu, Mask.mem_union.mpr (.inr hs)⟩

/-- E5. With the same rules and candidate universe, proving B ⊆ U and updating
    the cached frontier gives precisely the recomputed result, up to order. -/
theorem e5_incremental (R : Graph n) (F : Mask n) (g : Node n) (hb : B ⊆ U) :
    (needs R (F ∪ B) U g).Perm (update (needs R F U g) B) := by
  have minimal : Antichain (update (needs R F U g) B) := minimize_antichain _
  apply antichain_perm (needs_antichain ..) minimal
  intro s
  rw [covers_update, covers_needs, covers_needs, factor_new_facts hb, Mask.union_assoc]

/-- Non-vacuity is part of the definition. An unreachable goal has no
    mandatory helpers. A goal already proved from F has none either. -/
def Mandatory (R : Graph n) (F U : Mask n) (g i : Node n) : Prop :=
  needs R F U g ≠ [] ∧ ∀ M ∈ needs R F U g, i ∈ M

/-- E6. A helper on every minimal route occurs in every admissible sufficient
    set. The converse and existence of a route are included as well. -/
theorem e6_mandatory :
    Mandatory R F U g i ↔ g ∈ closure R (F ∪ U) ∧
      ∀ S : Mask n, S ⊆ U → g ∈ closure R (F ∪ S) → i ∈ S := by
  constructor
  · rintro ⟨hne, all⟩
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
    refine ⟨(e4_exact (Mask.subset_refl U)).mpr ⟨m, hm, needs_admissible hm⟩, ?_⟩
    intro s hs d
    obtain ⟨a, ha, le⟩ := e2_completeness hs d
    exact le (all a ha)
  · rintro ⟨hu, all⟩
    obtain ⟨m, hm, _⟩ := e2_completeness (Mask.subset_refl U) hu
    exact ⟨fun he => by rw [he] at hm; contradiction,
      fun a ha => all a (needs_admissible ha) (e1_sufficiency ha)⟩

/-- Query necessity using only two Boolean closures. This avoids construction
    of the (possibly exponential) family of minimal supports. -/
def mandatory (R : Graph n) (F U : Mask n) (g i : Node n) : Bool :=
  (closure R (F ∪ U)).test g && !(closure R (F ∪ (U \ {i}))).test g

theorem mandatory_correct : mandatory R F U g i = true ↔ Mandatory R F U g i := by
  rw [e6_mandatory, mandatory, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
  change g ∈ closure R (F ∪ U) ∧ g ∉ closure R (F ∪ (U \ {i})) ↔ _
  constructor
  · rintro ⟨ok, no⟩
    refine ⟨ok, ?_⟩
    intro s hs d
    by_cases present : i ∈ s
    · exact present
    · exfalso
      apply no
      apply mem_closure.mpr
      apply (mem_closure.mp d).monotone
      intro j hj
      apply Mask.mem_union.mpr
      rcases Mask.mem_union.mp hj with h | h
      · exact .inl h
      · exact .inr (Mask.mem_diff.mpr ⟨hs h, fun he => present (Mask.mem_singleton.mp he ▸ h)⟩)
  · rintro ⟨ok, all⟩
    refine ⟨ok, fun d => ?_⟩
    have hi := all (U \ {i}) (fun _ h => (Mask.mem_diff.mp h).1) d
    exact (Mask.mem_diff.mp hi).2 (Mask.mem_singleton.mpr rfl)

end LeanHammerPlusPlus.Planner
