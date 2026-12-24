import LeanHammerPlusPlus

/-! Smoke tests for the two candidate generators. Run this file only
    when HAMMERPP_CVC5 points to a local cvc5 executable. -/

open Lean Elab Command LeanHammerPlusPlus.AlgITP.Discovery

run_cmd liftTermElabM do
  let stop := (← IO.monoMsNow) + 10000
  let some 2 ← abduct "(op l r)" [] stop
    | throwError "Could not recover the homomorphism candidate"
  let some [.add 0 1] ← synth [⟨["x", "y"], [⟨[1,2], 0, 3⟩, ⟨[4,1], 1, 6⟩]⟩] [] stop
    | throwError "Could not recover addition"
