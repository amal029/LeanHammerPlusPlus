import LeanHammerPlusPlus.AlgITP.Abstraction
import LeanHammerPlusPlus.AlgITP.Transport

/-! Checked generalization of a persistent proof. G3 lives in Abstraction.
    Dependency order is checked on the concrete declarations. Lambda
    introduction and specialization use the dependent domains themselves. -/
open Lean
namespace LeanHammerPlusPlus.AlgITP.Store.Generalization

/-- Only dependencies on the source signature need new binders. -/
def refs (scope : String) (term : Expr) : List Name :=
  term.getUsedConstants.toList.filter (fun n => n.toString.startsWith (scope ++ "."))

def names (xs : List Symbol) : List Name := xs.map fun x => x.term.constName!

def ordered (scope : String) (seen : List Name) : List Symbol → Bool
  | [] => true
  | s :: tail =>
    !seen.contains s.term.constName! && (refs scope s.type).all seen.contains &&
      ordered scope (s.term.constName! :: seen) tail

inductive InOrder (scope : String) : List Name → List Symbol → Prop where
  | nil (seen) : InOrder scope seen []
  | cons {seen s tail} (fresh : s.term.constName! ∉ seen)
      (earlier : ∀ n ∈ refs scope s.type, n ∈ seen)
      (more : InOrder scope (s.term.constName! :: seen) tail) :
      InOrder scope seen (s :: tail)

/-- A certificate ties the actual archived row to the proposed interpretation.
    Symbols and slot roles are taken from the receiver's public signature. -/
def checkFrame (row : Entry) (symbols : Array Symbol) (body claim schema : Expr) : Bool :=
  let xs := symbols.toList
  let scope := row.source.scope
  ordered scope [] xs &&
    (refs scope body ++ refs scope claim).all (names xs).contains &&
    Transport.checkArgs symbols claim row.slots.toList (symbols.map (·.term)).toList schema

private theorem order_of_check {scope : String} {seen : List Name} {xs : List Symbol}
    (h : ordered scope seen xs = true) : InOrder scope seen xs := by
  induction xs generalizing seen with
  | nil => exact .nil _
  | cons s tail ih =>
    simp only [ordered, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.contains_iff_mem] at h
    exact .cons (by simpa using h.1.1) h.1.2 (ih h.2)

variable {row : Entry} {symbols : Array Symbol} {body claim schema : Expr}

/-- G2. No repeated declarations or forward references. Every supplied
    slot has the required role and the domain after prefix substitution. -/
theorem g2_signature_well_formed (h : checkFrame row symbols body claim schema = true) :
    InOrder row.source.scope [] symbols.toList ∧
    Transport.Interprets symbols claim row.slots.toList (symbols.map (·.term)).toList schema := by
  simp only [checkFrame, Bool.and_eq_true] at h
  exact ⟨order_of_check h.1.1, Transport.checkArgs_sound h.2⟩

private theorem predecessor {scope : String} {seen : List Name} {xs : List Symbol}
    (orderedSlots : InOrder scope seen xs) {s : Symbol} (mem : s ∈ xs)
    {n : Name} (dep : n ∈ refs scope s.type) : n ∈ seen ∨ n ∈ names xs := by
  induction orderedSlots with
  | nil => simp at mem
  | @cons seen a tail fresh earlier more ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl (earlier n dep)
    · rcases ih mem with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact .inr (List.mem_cons.mpr (.inl h))
        · exact .inl h
      · exact .inr (List.mem_cons.mpr (.inr h))

/-- The least dependency closure of the source expression and its type. -/
inductive Needed (scope : String) (xs : List Symbol) (value ty : Expr) : Name → Prop where
  | direct {n} : n ∈ refs scope value ++ refs scope ty → Needed scope xs value ty n
  | domain {s : Symbol} {n} : Needed scope xs value ty s.term.constName! →
      s ∈ xs → n ∈ refs scope s.type → Needed scope xs value ty n

/-- G1. Every dependency, including chains of domain dependencies, has
    a slot. This assertion does not claim that all slots are necessary. -/
theorem g1_dependency_closure (h : checkFrame row symbols body claim schema = true)
    {n : Name} (required : Needed row.source.scope symbols.toList body claim n) :
    n ∈ names symbols.toList := by
  have wf := (g2_signature_well_formed h).1
  induction required with
  | direct hi =>
    simp only [checkFrame, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    exact h.1.2 _ hi
  | domain _ mem dep _ =>
    exact (predecessor wf mem dep).resolve_left (by simp)

/-- All law slots must receive an actual proof of the substituted domain.
    The suffix is interpreted with precisely the selected argument. -/
inductive SuppliesLaws (Γ : Transport.Context) (target : Array Symbol) :
    List Slot → List Expr → Expr → Prop where
  | done (ty) : SuppliesLaws Γ target [] [] ty
  | step {slot : Slot} {tail a args n dom b bi}
      (law : slot.role = "law" → Γ.HasType a dom ∧
        ∃ s ∈ target.toList, s.role = "law" ∧ (s.term == a) = true)
      (more : SuppliesLaws Γ target tail args (b.instantiate1 a)) :
      SuppliesLaws Γ target (slot :: tail) (a :: args) (.forallE n dom b bi)

private theorem laws_of_interpretation (Γ : Transport.Context) (env : Γ.Realizes symbols)
    {slots : List Slot} {args : List Expr}
    (interp : Transport.Interprets symbols claim slots args schema) :
    SuppliesLaws Γ symbols slots args schema := by
  induction interp with
  | done => exact .done _
  | step s mem ht hr hd _ ih =>
    refine .step (fun law => ⟨env s mem _ _ ht hd, s, mem, ?_, ht⟩) ih
    exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hr).1).trans law

/-- G4. Every accepted assignment supplies all declared laws, even when
    prior substitutions change the required equation. -/
theorem g4_law_preservation (Γ : Transport.Context) (env : Γ.Realizes symbols)
    {b : Binding} (ok : Transport.valid row symbols schema b = true) :
    SuppliesLaws Γ symbols row.slots.toList b.args.toList schema :=
  laws_of_interpretation Γ env (Transport.checkArgs_sound ok)

/-- Kernel interface for the expression-level introduction rule. The
    context is the stack of previously introduced dependent domains. -/
structure Typing where
  HasType : List Expr → Expr → Expr → Prop
  IsType : List Expr → Expr → Prop
  intro : ∀ {ctx n dom p t info}, IsType ctx dom → HasType (dom :: ctx) p t →
    HasType ctx (.lam n dom p info) (.forallE n dom t info)

/-- Only the open body needs a typing derivation. Every extension also
    requires formation of its next domain in the current local context. -/
inductive OpenBody (K : Typing) : List Expr → List Slot → Expr → Expr → Prop where
  | base {ctx p t} : K.HasType ctx p t → OpenBody K ctx [] p t
  | bind {ctx slot slots n dom p t info} : K.IsType ctx dom →
      OpenBody K (dom :: ctx) slots p t →
      OpenBody K ctx (slot :: slots) (.lam n dom p info) (.forallE n dom t info)

/-- G5. Discharge the checked open body using only dependent introduction. -/
theorem g5_typing_preservation {K : Typing} {ctx : List Expr} {slots : List Slot}
    {p t : Expr} (w : OpenBody K ctx slots p t) : K.HasType ctx p t := by
  induction w with
  | base typed => exact typed
  | bind domain _ ih => exact K.intro domain ih

/-- An object-level proof of the open body under arbitrary assignments.
    In particular a proof argument to a law is bound, never postulated.
    The binders are heterogeneous, as in Transport.Specializes. -/
inductive Uniform : List Slot → Prop → Prop where
  | leaf (P : Prop) (p : P) : Uniform [] P
  | premise (slot : Slot) (slots : List Slot) (A : Prop) (B : A → Prop)
      (body : ∀ a, Uniform slots (B a)) : Uniform (slot :: slots) (∀ x, B x)
  | data (slot : Slot) (slots : List Slot) (A : Type) (B : A → Prop)
      (body : ∀ a, Uniform slots (B a)) : Uniform (slot :: slots) (∀ x, B x)
  | family (slot : Slot) (slots : List Slot) (A : Type 1) (B : A → Prop)
      (body : ∀ a, Uniform slots (B a)) : Uniform (slot :: slots) (∀ x, B x)

variable {slots : List Slot} {S P Q : Prop}

/-- G6. A checked open proof for arbitrary assignments closes to a theorem. -/
theorem g6_generalization_sound (w : Uniform slots S) : S := by
  induction w with
  | leaf _ p => exact p
  | premise _ _ _ _ _ ih => exact fun a => ih a
  | data _ _ _ _ _ ih => exact fun a => ih a
  | family _ _ _ _ _ ih => exact fun a => ih a

/-- G7. With the source arguments, recover the original proposition. -/
theorem g7_round_trip (w : Uniform slots S) (src : Transport.Specializes slots S P) : P :=
  Transport.crossTheoryTransport (g6_generalization_sound w) src

/-- G8. The same open proof suffices for both source and receiver. -/
theorem g8_generalize_and_transport (w : Uniform slots S)
    (src : Transport.Specializes slots S P) (dst : Transport.Specializes slots S Q) : P ∧ Q :=
  Transport.source_and_target (g6_generalization_sound w) src dst

end LeanHammerPlusPlus.AlgITP.Store.Generalization
