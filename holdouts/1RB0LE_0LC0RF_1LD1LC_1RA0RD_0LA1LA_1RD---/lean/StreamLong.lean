import Stream

/-!
# 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---: no halt in the first 10^17 steps

One evaluation of `run` (`Stream.lean`) over 2^26 levels, by `native_decide`.  Run it with `check_long.sh`, which loads
compiled code (11 minutes).
-/

namespace H52729

open TM

theorem bits_26 : 112000000 ≤ bits 32 26 4 := by native_decide

theorem runs_long : ∃ c, steps (10 ^ 17) (blankCfg .A) = some c :=
  runs_of_le bits_26 (by decide)

end H52729
