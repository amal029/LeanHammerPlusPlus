namespace Tail

inductive Spine where
  | empty : Spine
  | link : Nat → Spine → Spine
open Spine

def join : Spine → Spine → Spine
  | empty, ys => ys
  | link x xs, ys => link x (join xs ys)

def rev : Spine → Spine
  | empty => empty
  | link x xs => join (rev xs) (link x empty)

def revAcc : Spine → Spine → Spine
  | empty, acc => acc
  | link x xs, acc => revAcc xs (link x acc)

end Tail
