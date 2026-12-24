namespace TwoThree

inductive Count where
  | zero : Count
  | succ : Count → Count

def plus : Count → Count → Count
  | .zero, y => y
  | .succ x, y => .succ (plus x y)

inductive Tree where
  | tip : Count → Tree
  | two : Tree → Tree → Tree
  | three : Tree → Tree → Tree → Tree

def weight : Tree → Count
  | .tip n => n
  | .two l r => plus (weight l) (weight r)
  | .three l m r => plus (plus (weight l) (weight m)) (weight r)

def accumulate : Tree → Count → Count
  | .tip n, v => plus n v
  | .two l r, v => accumulate l (accumulate r v)
  | .three l m r, v => accumulate l (accumulate m (accumulate r v))

def flipTree : Tree → Tree
  | .tip n => .tip n
  | .two l r => .two (flipTree r) (flipTree l)
  | .three l m r => .three (flipTree r) (flipTree m) (flipTree l)

end TwoThree
