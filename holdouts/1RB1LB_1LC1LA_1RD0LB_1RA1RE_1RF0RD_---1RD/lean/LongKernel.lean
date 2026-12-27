import EpochFast

/-!
# No halt in the first 10^1620 steps, by Lean's kernel alone

`16 * 2^7 = 2,048` epochs of the proved epoch map from `(5, T0)`, by halving (`fast` in `EpochFast.lean`).
`EpochLong.lean` goes much further with compiled code (`native_decide`).
-/

namespace H89641.LongKernel

open TM

theorem passed : passes 1000000 7 (10 ^ 1620) = true := by decide +kernel

/-- **The first 2,048 epochs do not halt, and the machine does not halt in its first 10^1620 steps** (kernel). -/
theorem long_run : (∃ x, iter 1000000 (5, T0) (16 * 2 ^ 7) = .next x) ∧ ∃ c, steps (10 ^ 1620) init = some c :=
  no_halt_of_fast passed

end H89641.LongKernel
