import Stream

/-!
# 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---: no halt in the first 4 · 10^8 steps, by the kernel alone

`run` (`Stream.lean`) takes off 4,096 levels.  The kernel evaluates it in about a minute.
-/

namespace H52729

open TM

set_option maxRecDepth 100000 in
theorem bits_12 : 7600 ≤ bits 24 12 4 := by decide +kernel

theorem runs_kernel : ∃ c, steps (4 * 10 ^ 8) (blankCfg .A) = some c :=
  runs_of_le bits_12 (by decide)

end H52729
