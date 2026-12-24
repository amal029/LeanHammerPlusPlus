import LeanHammerPlusPlus.AlgITP.Store

/-! A structural reference implementation for the certificate checker.
All symbols in the persistent signature have concrete zero universe levels.
The list is in de Bruijn order, with the innermost parameter first. -/
open Lean
namespace LeanHammerPlusPlus.AlgITP.Store.Generalization

abbrev Key := Name × Nat

def Key.term (k : Key) : Expr := .const k.1 (List.replicate k.2 .zero)

def key? : Expr → Option Key
  | .const n us => if us.all Level.isZero then some (n,us.length) else none
  | _ => none

/-- Move under binders only in their bodies. The type and the value of a
    let binding are outside its scope. -/
def walk (var : Nat → Nat → Expr) (sym : Nat → Name → List Level → Expr)
    (d : Nat) : Expr → Expr
  | .bvar i => var d i
  | .const n us => sym d n us
  | .app f a => .app (walk var sym d f) (walk var sym d a)
  | .lam n t b bi => .lam n (walk var sym d t) (walk var sym (d+1) b) bi
  | .forallE n t b bi => .forallE n (walk var sym d t) (walk var sym (d+1) b) bi
  | .letE n t v b nd => .letE n (walk var sym d t) (walk var sym d v) (walk var sym (d+1) b) nd
  | .proj n i v => .proj n i (walk var sym d v)
  | .mdata m e => .mdata m (walk var sym d e)
  | e => e

def wellScoped (d : Nat) : Expr → Bool
  | .bvar i => decide (i < d)
  | .fvar _ | .mvar _ => false
  | .app f a => wellScoped d f && wellScoped d a
  | .lam _ t b _ | .forallE _ t b _ => wellScoped d t && wellScoped (d+1) b
  | .letE _ t v b _ => wellScoped d t && wellScoped d v && wellScoped (d+1) b
  | .proj _ _ v | .mdata _ v => wellScoped d v
  | _ => true

def bindConst (xs : List Key) (d : Nat) (n : Name) (us : List Level) : Expr :=
  let k := (n,us.length)
  if us.all Level.isZero && xs.contains k then .bvar (d + xs.idxOf k) else .const n us

def plugVar (xs : List Key) (d i : Nat) : Expr :=
  if i < d then .bvar i else
    match xs[i-d]? with
    | some k => Key.term k
    | none => .bvar i

def abstractAt (xs : List Key) := walk (fun _ => Expr.bvar) (bindConst xs)
def restoreAt (xs : List Key) := walk (plugVar xs) (fun _ => Expr.const)

private theorem zero_levels (us : List Level) (h : us.all Level.isZero = true) :
    List.replicate us.length Level.zero = us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hu : u = .zero := by cases u <;> simp_all [Level.isZero]
    rw [List.length_cons, List.replicate_succ, ih h.2, hu]

private theorem restore_const (xs : List Key) (n : Name) (us : List Level) (d : Nat) :
    restoreAt xs d (bindConst xs d n us) = .const n us := by
  simp only [bindConst, Bool.and_eq_true, List.contains_iff_mem]
  split
  · rename_i h
    have slot := List.idxOf_lt_length_iff.mpr h.2
    simp only [restoreAt, walk, plugVar, Nat.not_lt_of_ge (Nat.le_add_right _ _),
      ↓reduceIte, Nat.add_sub_cancel_left, List.getElem?_eq_getElem slot,
      List.getElem_idxOf slot, Key.term, zero_levels us h.1]
  · rfl

/-- G3. Locally bound variables retain their index. Replacing signature
    constants with outer variables is left-invertible at every binder depth.
    This is an equality of expressions, including binder names and metadata. -/
theorem g3_capture_free (xs : List Key) (d : Nat) (e : Expr) (h : wellScoped d e = true) :
    restoreAt xs d (abstractAt xs d e) = e := by
  induction e generalizing d with
  | bvar i =>
    have hi : i < d := of_decide_eq_true h
    simp [abstractAt, restoreAt, walk, plugVar, hi]
  | const n us => exact restore_const xs n us d
  | app f a ihf iha =>
    simp only [wellScoped, Bool.and_eq_true] at h
    specialize ihf d h.1
    specialize iha d h.2
    simp only [abstractAt, restoreAt, walk] at ihf iha ⊢
    rw [ihf,iha]
  | lam n t b bi iht ihb | forallE n t b bi iht ihb =>
    simp only [wellScoped, Bool.and_eq_true] at h
    specialize iht d h.1
    specialize ihb (d+1) h.2
    simp only [abstractAt, restoreAt, walk] at iht ihb ⊢
    rw [iht,ihb]
  | letE n t v b nd iht ihv ihb =>
    simp only [wellScoped, Bool.and_eq_true] at h
    specialize iht d h.1.1
    specialize ihv d h.1.2
    specialize ihb (d+1) h.2
    simp only [abstractAt, restoreAt, walk] at iht ihv ihb ⊢
    rw [iht,ihv,ihb]
  | mdata m b ih | proj n i b ih =>
    specialize ih d h
    simp only [abstractAt, restoreAt, walk] at ih ⊢
    rw [ih]
  | fvar | mvar | lit | sort => rfl

end LeanHammerPlusPlus.AlgITP.Store.Generalization
