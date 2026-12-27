import RoundsFast

/-!
# No halt in the first 10^46100 steps, by Lean's kernel alone

`16 * 2^13 = 131,072` rounds of the proved map from blank tape, by halving (`fast` in `RoundsFast.lean`).  `RoundsLong.lean`
goes much further with compiled code (`native_decide`).
-/

namespace H174634.LongKernel

open TM

theorem passed : passes 13 1 (10 ^ 46100) = true := by decide +kernel

/-- **The first 131,072 rounds do not halt, and the machine does not halt in its first 10^46100 steps** (kernel). -/
theorem long_run : (∃ n c, go (16 * 2 ^ 13) 0 0 = some (n, c) ∧ 1 ≤ c) ∧ ∃ c, steps (10 ^ 46100) init = some c :=
  no_halt_of_fast passed

end H174634.LongKernel
