import LeanHammerPlusPlus
import Examples.Inputs.P313

/-! Program fusion 3.13. Use the original operation names so the problem
    statement matches the benchmark. Set HAMMERPP_CVC5 before launching Lean.

    f10 assigns zero-based indices and sums index times value.
    f16 projects the weighted total from a fold that also returns the sum.
    See benchmarks/README.md for the dictionary and replay commands. -/

open ScopeOpt6ec0ef6819ae3ade

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
set_option hammerPlusPlus.timeoutMs 120000 in
theorem indexed_sum (xs : D3) : f10 xs = f16 xs := by
  hammer++
