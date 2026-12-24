namespace Chain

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

end Chain
