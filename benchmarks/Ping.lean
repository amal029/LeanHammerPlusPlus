import Hammer
import LeanHammerPlusPlus
set_option Elab.async false
set_option maxHeartbeats 0
set_option premiseSelection.downloadCache false
set_option trace.hammer.premises true
set_option trace.hammer.debug true
set_option trace.hammer.profiling true
set_option hammerPlusPlus.externalPremises true
set_option hammerPlusPlus.quick false
example (a b : Nat) (h : a < b) : a ≠ b := by
  hammer {wallclockTimeout := 12, solverLongTimeout := 8}
example (p : Prop) (h : p) : p := by hammer++
