import LeanHammerPlusPlus.Generalize

namespace LeanHammerPlusPlus

inductive Term (α : Type u) where
  | atom : α → Term α
  | app : Term α → Term α → Term α
  deriving DecidableEq, Repr, Inhabited

inductive Context (α : Type u) where
  | hole
  | inFn : Context α → Term α → Context α
  | inArg : Term α → Context α → Context α
  deriving Repr

def Context.plug : Context α → Term α → Term α
  | .hole, t => t
  | .inFn frame arg, t => .app (frame.plug t) arg
  | .inArg fn frame, t => .app fn (frame.plug t)

structure Gap (left right : Term α) where
  context : Context α
  leftResidual : Term α
  rightResidual : Term α
  recoverLeft : context.plug leftResidual = left
  recoverRight : context.plug rightResidual = right

def Gap.whole (left right : Term α) : Gap left right :=
  ⟨.hole, left, right, rfl, rfl⟩

/-- Pull out a common, one-hole application context, with checked reconstruction. -/
def factor [DecidableEq α] (left right : Term α) : Gap left right :=
  match left, right with
  | .app f x, .app g y =>
    if same : f = g then
      let child := factor x y
      ⟨.inArg f child.context, child.leftResidual, child.rightResidual,
        congrArg (Term.app f) child.recoverLeft,
        by simp only [Context.plug, child.recoverRight, same]⟩
    else if same : x = y then
      let child := factor f g
      ⟨.inFn child.context x, child.leftResidual, child.rightResidual,
        congrArg (fun t => Term.app t x) child.recoverLeft,
        by simp only [Context.plug, child.recoverRight, same]⟩
    else Gap.whole (.app f x) (.app g y)
  | l, r => Gap.whole l r

theorem factor_recovers [DecidableEq α] (left right : Term α) :
    (factor left right).context.plug (factor left right).leftResidual = left ∧
      (factor left right).context.plug (factor left right).rightResidual = right :=
  ⟨(factor left right).recoverLeft, (factor left right).recoverRight⟩

theorem factor_sound [DecidableEq α] (left right : Term α)
    (helper : (factor left right).leftResidual = (factor left right).rightResidual) :
    left = right :=
  (factor left right).recoverLeft.symm.trans
    ((congrArg (factor left right).context.plug helper).trans (factor left right).recoverRight)

theorem bridgeSound {α : Sort u} {β : Sort v} (context : α → β)
    {a b : α} {left right : β} (start : left = context a)
    (gap : a = b) (finish : right = context b) : left = right :=
  start.trans ((congrArg context gap).trans finish.symm)

theorem transportSound {ι : Sort u} (family : ι → Sort v)
    {i j : ι} (index : i = j) {a : family i} {b : family j}
    (residual : index ▸ a = b) : HEq a b := by
  cases index
  cases residual
  rfl

theorem transportExists {ι : Sort u} {i j : ι} (P : i = j → Prop)
    (index : i = j) (residual : P index) : ∃ eq, P eq :=
  ⟨index, residual⟩

/-- An equality and its premise remain valid under any interpretation satisfying those laws. -/
theorem interpretationSound {Spec : Sort u} {laws : Spec → Prop}
    {premise conclusion : Spec → Prop}
    (generalized : ∀ model, laws model → premise model → conclusion model)
    (model : Spec) (valid : laws model) (given : premise model) : conclusion model :=
  generalized model valid given

end LeanHammerPlusPlus
