import LeanHammerPlusPlus.AlgITP.Store

/-!
Transport through the persistent library. A search result is a proposal. Before
using it, replay the dependent binders of the installed declaration in order.
The executable check and the proof below use the same Lean expressions, slots,
symbol tables, bindings and candidate applications as the running tactic.
-/
open Lean
namespace LeanHammerPlusPlus.AlgITP.Store

structure Symbol where
  term : Expr
  type : Expr
  label : String
  role : String
  deriving Inhabited

structure Binding where
  type : Expr
  args : Array Expr
  deriving Inhabited

/-- The target signature and originating row travel with a proposal, including
    delayed proposals in the dynamic index. Arrays are shared. -/
structure Offer where
  entry : Entry
  symbols : Array Symbol
  packet : String
  form : String
  type : Expr
  args : Array Expr
  score : Nat
  deriving Inhabited

def Offer.source (o : Offer) : Source := o.entry.source
def Offer.binding (o : Offer) : Binding := ⟨o.type, o.args⟩

namespace Transport

/-- Recursors must agree on the eliminator used. The target's declaration
    order and names of its functions and constructors can differ. -/
def fitsRole (slot : Slot) (s : Symbol) : Bool :=
  s.role == slot.role && (slot.role != "recursor" ||
    (slot.label.splitOn ".").getLast? == (s.label.splitOn ".").getLast?)

/-- The law case uses exactly the same domain test as the data cases.
    The required domain already contains all earlier substitutions. -/
def matchesSlot (slot : Slot) (a dom : Expr) (s : Symbol) : Bool :=
  s.term == a && fitsRole slot s && s.type == clean dom

/-- Consume exactly the schema parameters. A remaining forall can be part
    of the theorem itself. Ignore the ranking score and the fingerprint. -/
def checkArgs (target : Array Symbol) (goal : Expr) :
    List Slot → List Expr → Expr → Bool
  | [], [], ty => clean ty == clean goal
  | slot :: slots, a :: args, .forallE _ dom body _ =>
      target.toList.any (matchesSlot slot a dom) &&
        checkArgs target goal slots args (body.instantiate1 a)
  | _, _, _ => false

/-- A derivation records an actual declaration from the receiving signature
    at every binder. It cannot end at an unsupplied law. -/
inductive Interprets (target : Array Symbol) (goal : Expr) :
    List Slot → List Expr → Expr → Prop where
  | done {ty} (same : (clean ty == clean goal) = true) :
      Interprets target goal [] [] ty
  | step {slot slots a args n dom body bi} (s : Symbol)
      (member : s ∈ target.toList)
      (term : (s.term == a) = true)
      (role : fitsRole slot s = true)
      (domain : (s.type == clean dom) = true)
      (rest : Interprets target goal slots args (body.instantiate1 a)) :
      Interprets target goal (slot :: slots) (a :: args) (.forallE n dom body bi)

theorem checkArgs_sound {target : Array Symbol} {goal ty : Expr} {slots : List Slot}
    {args : List Expr} (h : checkArgs target goal slots args ty = true) :
    Interprets target goal slots args ty := by
  induction slots generalizing args ty with
  | nil =>
    cases args with
    | nil => exact .done h
    | cons => simp [checkArgs] at h
  | cons slot slots ih =>
    cases args with
    | nil => simp [checkArgs] at h
    | cons a args =>
      cases ty <;> simp only [checkArgs, Bool.and_eq_true, List.any_eq_true,
        matchesSlot, Bool.false_eq_true] at h
      all_goals try contradiction
      obtain ⟨⟨s,mem,⟨ht,hr⟩,hd⟩,rest⟩ := h
      exact .step s mem ht hr hd (ih rest)

theorem checkArgs_iff {target : Array Symbol} {goal ty : Expr} {slots : List Slot}
    {args : List Expr} :
    checkArgs target goal slots args ty = true ↔ Interprets target goal slots args ty := by
  refine ⟨checkArgs_sound, fun h => ?_⟩
  induction h with
  | done same => exact same
  | step s mem ht hr hd _ ih =>
    simp only [checkArgs, Bool.and_eq_true, List.any_eq_true, matchesSlot]
    exact ⟨⟨s,mem,⟨ht,hr⟩,hd⟩,ih⟩

theorem Interprets.arity {target : Array Symbol} {goal ty : Expr} {slots : List Slot}
    {args : List Expr} (h : Interprets target goal slots args ty) :
    args.length = slots.length := by
  induction h with
  | done => rfl
  | step _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

/-- Interface to a typing judgment on Lean expressions. The application
    rule uses Lean's de Bruijn substitution. The two conversion conditions
    make the runtime's alpha comparison and metadata erasure explicit. -/
structure Context where
  HasType : Expr → Expr → Prop
  app : ∀ {f a n dom body bi}, HasType f (.forallE n dom body bi) →
    HasType a dom → HasType (mkApp f a) (body.instantiate1 a)
  convert : ∀ {p t u}, HasType p t → (clean t == clean u) = true → HasType p u

/-- Public declarations are typed at their registered normalized types.
    This is the only lookup premise. It concerns individual symbols, never
    a conclusion of transport or the type of an application. -/
def Context.Realizes (Γ : Context) (target : Array Symbol) : Prop :=
  ∀ s ∈ target.toList, ∀ a dom : Expr, (s.term == a) = true →
    (s.type == clean dom) = true → Γ.HasType a dom

/-- Each step supplies an argument of the current dependent domain. -/
theorem Interprets.apply (Γ : Context) {target : Array Symbol}
    (publicSymbols : Γ.Realizes target) {goal ty : Expr} {slots : List Slot}
    {args : List Expr} (h : Interprets target goal slots args ty)
    {p : Expr} (typed : Γ.HasType p ty) : Γ.HasType (args.foldl mkApp p) goal := by
  induction h generalizing p with
  | done same => exact Γ.convert typed same
  | step s mem ht _ hd _ ih =>
    exact ih (Γ.app typed (publicSymbols s mem _ _ ht hd))

/-- A type-checked generic packet may be used in any context realizing
    the chosen target signature. All operations below are on Store.Binding. -/
def valid (row : Entry) (target : Array Symbol) (schema : Expr) (b : Binding) : Bool :=
  checkArgs target b.type row.slots.toList b.args.toList schema

theorem transport_sound (Γ : Context) {row : Entry} {target : Array Symbol}
    {schema head : Expr} {b : Binding} (published : Γ.HasType head schema)
    (symbols : Γ.Realizes target) (ok : valid row target schema b = true) :
    Γ.HasType (mkAppN head b.args) b.type := by
  have h := (checkArgs_sound ok).apply Γ symbols published
  rw [Array.foldl_toList] at h
  exact h

/-- The installed packet is selected by the store. Concrete reuse is
    the empty substitution. Typed and cross-scope reuse consume all slots. -/
def application? (o : Offer) (head schema : Expr) : Option Expr :=
  if o.form == "ordinary" then
    if o.packet == o.entry.original && o.args.isEmpty && clean schema == clean o.type
    then some head else none
  else if (o.form == "typed" || o.form == "cross") &&
          !o.entry.generic.isEmpty && o.packet == o.entry.generic &&
          valid o.entry o.symbols schema o.binding then
    some (mkAppN head o.args)
  else none

/-- The result of the production admission check has the advertised type.
    No assumption about the generator, ranking or search bounds is required. -/
theorem crossTheoryTransport_sound (Γ : Context) {o : Offer} {head schema p : Expr}
    (published : Γ.HasType head schema) (symbols : Γ.Realizes o.symbols)
    (ok : application? o head schema = some p) : Γ.HasType p o.type := by
  unfold application? at ok
  split at ok
  · split at ok
    · rename_i h
      cases ok
      exact Γ.convert published (Bool.and_eq_true_iff.mp h).2
    · contradiction
  · split at ok
    · rename_i h
      cases ok
      exact transport_sound Γ published symbols (Bool.and_eq_true_iff.mp h).2
    · contradiction

/-!
The object-level result has no abstract typing relation. Its indices are
actual Lean propositions. Each step carries a term in the precise domain
required after the preceding substitutions. The three binder sorts cover
the monomorphic signatures published by this library, including eliminators
returning proofs. The expression-level theorem above has no sort bound.
-/

/-- A typed instantiation of the prefix of a stored theorem. -/
inductive Specializes : List Slot → Prop → Prop → Prop where
  | done (P : Prop) : Specializes [] P P
  | proof (slot : Slot) (rest : List Slot) (A : Prop) (B : A → Prop) (a : A) (Q : Prop)
      (tail : Specializes rest (B a) Q) : Specializes (slot :: rest) (∀ x, B x) Q
  | data (slot : Slot) (rest : List Slot) (A : Type) (B : A → Prop) (a : A) (Q : Prop)
      (tail : Specializes rest (B a) Q) : Specializes (slot :: rest) (∀ x, B x) Q
  | family (slot : Slot) (rest : List Slot) (A : Type 1) (B : A → Prop) (a : A) (Q : Prop)
      (tail : Specializes rest (B a) Q) : Specializes (slot :: rest) (∀ x, B x) Q

/-- A certificate for the receiving theory and a proof of the portable
    schema suffice. No source declarations occur in the assumptions. -/
theorem crossTheoryTransport {slots : List Slot} {schema target : Prop}
    (published : schema) (binding : Specializes slots schema target) : target := by
  induction binding with
  | done => exact published
  | proof _ _ _ _ a _ _ ih => exact ih (published a)
  | data _ _ _ _ a _ _ ih => exact ih (published a)
  | family _ _ _ _ a _ _ ih => exact ih (published a)

/-- A single checked schema can reconstruct the source and transfer to the
    target, even when the obligations are propositions about different types. -/
theorem source_and_target {slots : List Slot} {schema source target : Prop}
    (published : schema) (src : Specializes slots schema source)
    (dst : Specializes slots schema target) : source ∧ target :=
  ⟨crossTheoryTransport published src, crossTheoryTransport published dst⟩

open Lean Meta

/-- Reify a concrete argument list as a dependent proof of `Specializes`.
    Lean checks the entire witness. No symbol table or hash is trusted here. -/
private def witness (goal : Expr) :
    List Slot → List Expr → Expr → MetaM (Expr × Expr)
  | [], [], ty => do
    let nil := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Slot)
    return (nil, mkApp (mkConst ``Specializes.done) ty)
  | slot :: slots, a :: args, .forallE n dom body bi => do
    let (rest, tail) ← witness goal slots args (body.instantiate1 a)
    let s := mkApp2 (mkConst ``Slot.mk) (toExpr slot.label) (toExpr slot.role)
    let xs := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Slot) s rest
    let u ← getLevel dom
    let ctor ←
      if u == .zero then pure ``Specializes.proof
      else if u == .succ .zero then pure ``Specializes.data
      else if u == .succ (.succ .zero) then pure ``Specializes.family
      else throwError "unsupported certificate universe {u}"
    let family := Expr.lam n dom body bi
    let term := mkAppN (mkConst ctor) #[s,rest,dom,family,a,goal,tail]
    return (xs,term)
  | _, _, _ => throwError "incomplete signature substitution"

/-- Independently audit the same schema, arguments and advertised type as
    the executable checker. Return the certificate and the transported proof.
    This path is for offline verification. Saved proof terms need only the
    ordinary application, so downstream replay requires no planner imports. -/
def certify (o : Offer) (head : Expr) : MetaM (Expr × Expr) := do
  let schema ← inferType head
  let some _ := application? o head schema | throwError "unaccepted library binding"
  let slots := if o.form == "ordinary" then [] else o.entry.slots.toList
  let (xs,cert) ← witness o.type slots o.args.toList schema
  let proof := mkAppN (mkConst ``crossTheoryTransport) #[xs,schema,o.type,head,cert]
  checkWithKernel proof
  unless ← isDefEq (← inferType proof) o.type do throwError "incorrect transport conclusion"
  return (cert, proof)


end Transport
end LeanHammerPlusPlus.AlgITP.Store
