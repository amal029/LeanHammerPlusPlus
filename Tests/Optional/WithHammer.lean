import Hammer
import LeanHammerPlusPlus
set_option premiseSelection.downloadCache false
set_option hammerPlusPlus.quick false
set_option hammerPlusPlus.timeoutMs 8000
theorem plannerOrHammer (p : Prop) (h : p) : p := by hammer++
example (n : Nat) : n + 1 = Nat.succ n := by hammer++?
theorem smokeUsingHammer (P Q : Prop) (h : P) (hh : P → Q) : Q := by
  run_tac LeanHammerPlusPlus.runStock 6
#print axioms plannerOrHammer
#print axioms smokeUsingHammer
