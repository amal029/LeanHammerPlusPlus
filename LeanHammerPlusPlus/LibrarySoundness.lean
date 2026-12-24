import LeanHammerPlusPlus.AlgITP.Generalization
import LeanHammerPlusPlus.Planner.Needs

/-!
Library safety for persistent proof reuse. A meaning associates the full
published type with a row, not a hash or a retrieval score. At the IO boundary
the Lean kernel checks the declaration at that type. These statements do not
assume that search succeeds, or that the index enumerates all solutions.
-/
namespace LeanHammerPlusPlus.LibrarySoundness
open AlgITP.Store Planner
universe u v
abbrev Meaning := Entry → Prop
def Sound (E : Meaning) (lib : List Entry) := ∀ r ∈ lib, E r
def Compatible (small big : Meaning) (lib : List Entry) :=
  ∀ r ∈ lib, small r ↔ big r
def Available (E : Meaning) (lib : List Entry) (P : Prop) :=
  ∃ r ∈ lib, Transport.Specializes r.slots.toList (E r) P

variable {E E₁ E₂ : Meaning} {A B : List Entry} {P Q R : Prop}

/-- L-T1. Every argument in the trace inhabits the domain after the previous
substitutions, including all dependent proof arguments. -/
theorem lt1_retrieve (ok : Sound E A) (q : Available E A P) : P := by
  obtain ⟨r,mem,b⟩ := q
  exact Transport.crossTheoryTransport (ok r mem) b

/-- Executable counterpart for the Store.Offer checked by the tactic. -/
theorem lt1_application (Γ : Transport.Context) {o : Offer} {head schema p : Lean.Expr}
    (h : Γ.HasType head schema) (env : Γ.Realizes o.symbols)
    (accepted : Transport.application? o head schema = some p) :
    Γ.HasType p o.type := Transport.crossTheoryTransport_sound Γ h env accepted

/-- L-T2. Transport over the receiver's actual family preserves a
specialized predicate. Index equality must itself be proved. -/
theorem lt2_index {I : Sort u} {F : I → Sort v} (D : ∀ i, F i → Prop)
    {i j : I} (e : i = j) {x : F i} {y : F j} (align : (e ▸ x : F j) = y)
    (ok : Sound E A) (b : Available E A (D i x)) : D j y := by
  cases e
  change x = y at align
  cases align
  exact lt1_retrieve ok b

/-- L-T3. An arbitrary finite family of remaining laws can be supplied by
different rows of a compatible library. -/
theorem lt3_discharge {n : Nat} (laws : Fin n → Prop) (ok : Sound E A)
    (rule : Available E A ((∀ i, laws i) → P))
    (w : ∀ i, Available E A (laws i)) : P :=
  lt1_retrieve ok rule fun i => lt1_retrieve ok (w i)

/-- L-T4. Both polarities of a representation change are justified. -/
theorem lt4_equivalence (ok : Sound E A) (b : Available E A (P ↔ Q)) :
    (Q → P) ∧ (P → Q) :=
  ⟨(lt1_retrieve ok b).mpr, (lt1_retrieve ok b).mp⟩

/-- L-T5. A canonical merge may drop aliases but must never invent an
unchecked row. It is enough for interpretations to agree on their own rows. -/
theorem lt5_merge (ha : Sound E₁ A) (hb : Sound E₂ B)
    (ca : Compatible E₁ E A) (cb : Compatible E₂ E B)
    {merged : List Entry} (origin : ∀ r ∈ merged, r ∈ A ∨ r ∈ B) :
    Sound E merged := by
  intro r mem
  rcases origin r mem with a | b
  · exact (ca r a).mp (ha r a)
  · exact (cb r b).mp (hb r b)

/-- L-T6. Preserve the old specializations even when a canonical
representative replaces the original row. -/
def Extends (E₁ E₂ : Meaning) (A B : List Entry) :=
  ∀ r ∈ A, ∃ s ∈ B, r.slots = s.slots ∧ E₁ r = E₂ s

theorem lt6_preserve (extension : Extends E₁ E₂ A B) (q : Available E₁ A P) :
    Available E₂ B P := by
  obtain ⟨r,h,b⟩ := q
  obtain ⟨s,m,es,et⟩ := extension r h
  exact ⟨s,m,es ▸ (et ▸ b : Transport.Specializes r.slots.toList (E₂ s) P)⟩

/-- L-T7. Use an existing minimal support only for the same interpreted graph.
A changed graph needs a new support. -/
theorem lt7_resume {n : Nat} {G : Graph n} (I : Interpretation G)
    {F U M : Mask n} {g : Node n} (facts : I.Proves F)
    (route : M ∈ needs G F U g) (ok : Sound E A)
    (ready : ∀ i ∈ M, Available E A (I.sequent i).Valid) :
    (I.sequent g).Valid :=
  proof_of_support I facts route (fun i mem => lt1_retrieve ok (ready i mem))

/-- Each generation must supply a fresh uniform certificate under the
previous result. Re-generalizing by simply dropping premises is impossible. -/
inductive Lineage (E : Meaning) (lib : List Entry) : Prop → Prop where
  | read {P : Prop} (q : Available E lib P) : Lineage E lib P
  | publish {P Q R : Prop} {slots : List Slot} {schema : Prop}
      (prev : Lineage E lib P)
      (build : P → Generalization.Uniform slots schema)
      (source : Transport.Specializes slots schema Q)
      (dest : Transport.Specializes slots schema R) :
      Lineage E lib R

/-- L-T8. Soundness under arbitrarily many finite generations. -/
theorem lt8_generations (ok : Sound E A) (chain : Lineage E A P) : P := by
  induction chain with
  | read q => exact lt1_retrieve ok q
  | publish _ build src dst ih =>
    exact (Generalization.g8_generalize_and_transport (build ih) src dst).2

end LeanHammerPlusPlus.LibrarySoundness
