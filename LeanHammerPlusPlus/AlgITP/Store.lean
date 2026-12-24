import Lean
import Lean.Replay
open Lean Meta

namespace LeanHammerPlusPlus.AlgITP.Store

structure Source where
  idx : Nat
  scope : String
  path : String
  name : String
  goal : String
  helper : Bool
  deriving ToJson, FromJson, Inhabited

structure Slot where
  label : String
  role : String
  deriving ToJson, FromJson, Inhabited

structure Entry where
  source : Source
  original : String
  generic : String := ""
  slots : Array Slot := #[]
  symbols : Array String := #[]
  fingerprint : String := ""
  deriving ToJson, FromJson, Inhabited

def safe (c : ConstantInfo) : Bool :=
  !c.isUnsafe && !c.isPartial && !c.isAxiom && !c.type.hasMVar && !c.type.hasFVar &&
    !c.type.hasSorry && (c.value? (allowOpaque := true)).any fun v =>
      !v.hasMVar && !v.hasFVar && !v.hasSorry

/-- Alpha normalization, including the names of the type and law parameters. -/
partial def clean : Expr → Expr
  | .forallE _ t b _ => .forallE .anonymous (clean t) (clean b) .default
  | .lam _ t b _ => .lam .anonymous (clean t) (clean b) .default
  | .mdata _ e => clean e
  | .app f a => .app (clean f) (clean a)
  | e => e

end LeanHammerPlusPlus.AlgITP.Store
