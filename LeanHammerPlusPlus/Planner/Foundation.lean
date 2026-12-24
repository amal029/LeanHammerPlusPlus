import Std

/-!
Finite, positive proof graphs. The untrusted input is the topology. An
interpretation supplies the actual propositions and proof of every refinement.
Only whole, context-closed obligations can be identified by a single node.
-/
namespace LeanHammerPlusPlus.Planner

abbrev Node (n : Nat) := Fin n

/-- A finite set of graph nodes. Membership and inclusion are executable. -/
structure Mask (n : Nat) where
  test : Node n → Bool

variable {n : Nat}

namespace Mask
instance : Membership (Node n) (Mask n) := ⟨fun s i => s.test i = true⟩
instance (s : Mask n) (i : Node n) : Decidable (i ∈ s) :=
  inferInstanceAs (Decidable (s.test i = true))
instance : EmptyCollection (Mask n) := ⟨⟨fun _ => false⟩⟩
instance : Singleton (Node n) (Mask n) := ⟨fun i => ⟨fun j => decide (j = i)⟩⟩
instance : Union (Mask n) := ⟨fun a b => ⟨fun i => a.test i || b.test i⟩⟩
instance : Inter (Mask n) := ⟨fun a b => ⟨fun i => a.test i && b.test i⟩⟩
instance : SDiff (Mask n) := ⟨fun a b => ⟨fun i => a.test i && !b.test i⟩⟩
instance : HasSubset (Mask n) := ⟨fun a b => ∀ ⦃i⦄, i ∈ a → i ∈ b⟩
instance : HasSSubset (Mask n) := ⟨fun a b => a ⊆ b ∧ ¬ b ⊆ a⟩
instance (a b : Mask n) : Decidable (a ⊆ b) :=
  inferInstanceAs (Decidable (∀ i : Fin n, a.test i = true → b.test i = true))

def ofList (xs : List (Node n)) : Mask n := ⟨fun i => xs.contains i⟩
def toList (a : Mask n) : List (Node n) := (List.finRange n).filter a.test

variable {i j : Node n} {a b c : Mask n}

@[simp] theorem mem_ofList {xs : List (Node n)} : i ∈ ofList xs ↔ i ∈ xs :=
  List.contains_iff_mem
@[simp] theorem mem_toList : i ∈ a.toList ↔ i ∈ a := by
  simp only [toList, List.mem_filter, List.mem_finRange, true_and]
  rfl
@[simp] theorem not_mem_empty : i ∉ (∅ : Mask n) := Bool.false_ne_true
@[simp] theorem mem_singleton : i ∈ ({j} : Mask n) ↔ i = j := decide_eq_true_iff
@[simp] theorem mem_union : i ∈ a ∪ b ↔ i ∈ a ∨ i ∈ b := Bool.or_eq_true_iff
@[simp] theorem mem_inter : i ∈ a ∩ b ↔ i ∈ a ∧ i ∈ b := Bool.and_eq_true_iff
@[simp] theorem mem_diff : i ∈ a \ b ↔ i ∈ a ∧ i ∉ b := by
  change (a.test i && !b.test i) = true ↔ a.test i = true ∧ ¬ b.test i = true
  simp

theorem subset_refl (a : Mask n) : a ⊆ a := fun _ h => h
theorem trans (hab : a ⊆ b) (hbc : b ⊆ c) : a ⊆ c := fun _ hi => hbc (hab hi)
theorem antisymm (hab : a ⊆ b) (hba : b ⊆ a) : a = b := by
  cases a with
  | mk f =>
    cases b with
    | mk g =>
      congr 1
      funext i
      exact Bool.eq_iff_iff.mpr ⟨@hab i, @hba i⟩

instance : DecidableEq (Mask n) := fun a b =>
  if h : a ⊆ b ∧ b ⊆ a then isTrue (antisymm h.1 h.2)
  else isFalse fun e => h (e ▸ And.intro (subset_refl a) (subset_refl a))

@[simp] theorem empty_subset (a : Mask n) : ∅ ⊆ a :=
  fun _ hi => (not_mem_empty hi).elim
@[simp] theorem singleton_subset : ({i} : Mask n) ⊆ a ↔ i ∈ a :=
  ⟨fun h => h (mem_singleton.mpr rfl), fun h _ hj => (mem_singleton.mp hj).symm ▸ h⟩
@[simp] theorem union_subset : a ∪ b ⊆ c ↔ a ⊆ c ∧ b ⊆ c :=
  ⟨fun h => ⟨fun _ ha => h (mem_union.mpr (.inl ha)),
              fun _ hb => h (mem_union.mpr (.inr hb))⟩,
   fun h _ hi => (mem_union.mp hi).elim (fun ha => h.1 ha) (fun hb => h.2 hb)⟩

theorem inter_eq_right (h : b ⊆ a) : a ∩ b = b :=
  antisymm (fun _ hi => (mem_inter.mp hi).2) (fun _ hi => mem_inter.mpr ⟨h hi, hi⟩)

theorem inter_left (a b : Mask n) : a ∩ b ⊆ a := fun _ h => (mem_inter.mp h).1
theorem inter_right (a b : Mask n) : a ∩ b ⊆ b := fun _ h => (mem_inter.mp h).2

theorem diff_subset_iff : a \ b ⊆ c ↔ a ⊆ b ∪ c := by
  constructor
  · intro h i hi
    by_cases hb : i ∈ b
    · exact mem_union.mpr (.inl hb)
    · exact mem_union.mpr (.inr (h (mem_diff.mpr ⟨hi, hb⟩)))
  · intro h i hi
    obtain ⟨ha, hb⟩ := mem_diff.mp hi
    exact (mem_union.mp (h ha)).resolve_left hb

theorem union_assoc (a b c : Mask n) : (a ∪ b) ∪ c = a ∪ (b ∪ c) := by
  apply antisymm <;> intro i hi <;> simpa only [mem_union, or_assoc] using hi

end Mask

/-- The context may be a dependent telescope. Proof hypotheses belong to
    that context, not to the graph's global fact set. -/
structure Sequent where
  Context : Sort u
  target : Context → Prop

def Sequent.Valid (s : Sequent) : Prop := ∀ ρ, s.target ρ

structure Rule (n : Nat) where
  parent : Node n
  children : List (Node n)
  deriving Repr, DecidableEq

abbrev Graph (n : Nat) := List (Rule n)

/-- Least derivability, independently of the search algorithm. This inductive
    definition admits only finite proof trees. Even a self-loop needs a seed. -/
inductive Derives (R : Graph n) (F : Mask n) : Node n → Prop where
  | fact {i} (h : i ∈ F) : Derives R F i
  | step (r : Rule n) (h : r ∈ R)
      (children : ∀ i ∈ r.children, Derives R F i) : Derives R F r.parent

/-- The obligation the metaprogram must discharge before admitting a rule.
    Different nodes can have different local contexts. -/
structure Interpretation (R : Graph n) where
  sequent : Node n → Sequent.{u}
  refine : ∀ r ∈ R, (∀ i ∈ r.children, (sequent i).Valid) → (sequent r.parent).Valid

variable {R : Graph n} {F F' : Mask n} {g : Node n}

theorem Derives.monotone (h : Derives R F g) (incl : F ⊆ F') : Derives R F' g := by
  induction h with
  | fact h => exact .fact (incl h)
  | step r hr _ ih => exact .step r hr ih

def Interpretation.Proves (I : Interpretation R) (S : Mask n) : Prop :=
  ∀ i ∈ S, (I.sequent i).Valid

theorem Derives.sound (d : Derives R F g) (I : Interpretation R) (hF : I.Proves F) :
    (I.sequent g).Valid := by
  induction d with
  | fact h => exact hF _ h
  | step r hr _ ih => exact I.refine r hr ih

end LeanHammerPlusPlus.Planner
