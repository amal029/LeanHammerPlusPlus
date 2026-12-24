namespace Peano

inductive Count where
  | zero : Count
  | succ : Count → Count

def plus : Count → Count → Count
  | .zero, y => y
  | .succ x, y => .succ (plus x y)

def times : Count → Count → Count
  | .zero, _ => .zero
  | .succ x, y => plus y (times x y)

end Peano
