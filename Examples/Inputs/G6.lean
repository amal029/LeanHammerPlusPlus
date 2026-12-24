namespace Summation

inductive Tree where
  | empty
  | node : Nat → Tree → Tree → Tree

def sumAcc : Nat → Tree → Nat
  | acc, .empty => acc
  | acc, .node x l r => sumAcc (sumAcc acc l + x) r

def parallelSum : Tree → Nat
  | .empty => 0
  | .node x l r => parallelSum r + (parallelSum l + x)

end Summation
