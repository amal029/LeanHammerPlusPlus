namespace Branches

inductive Tree where
  | leaf : Nat → Tree
  | node : Tree → Tree → Tree

def mirror : Tree → Tree
  | .leaf x => .leaf x
  | .node l r => .node (mirror r) (mirror l)

end Branches
