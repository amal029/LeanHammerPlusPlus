import Examples.Induction

/-! Skip construction of a mirrored tree when only one leaf is needed. -/

namespace Branches

def leftmost : Tree → Nat
  | .leaf n => n
  | .node l _ => leftmost l

def rightmost : Tree → Nat
  | .leaf n => n
  | .node _ r => rightmost r

theorem skipMirror (t : Tree) :
    leftmost (mirror t) = rightmost t := by
  hammer++

end Branches
