import MapFast

/-!
# No halt in the first 10^16360 steps, by Lean's kernel alone

`16 * 2^12 = 65,536` E-steps of the proved map from `E(4, 124)`, by halving (`fast` in `MapFast.lean`).  `MapLong.lean`
goes much further with compiled code (`native_decide`).
-/

namespace H48788.LongKernel

open TM

theorem passed : passes 12 (10 ^ 16360) = true := by decide +kernel

/-- **The counter stays positive for the first 65,536 E-steps, and the machine does not halt in its first 10^16360
steps** (kernel). -/
theorem long_run : (∃ a m, go (16 * 2 ^ 12) 4 124 = some (a, m) ∧ 1 ≤ a) ∧ ∃ c, steps (10 ^ 16360) init = some c :=
  no_halt_of_fast passed

end H48788.LongKernel
