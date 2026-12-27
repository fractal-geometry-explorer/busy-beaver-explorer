import Run

/-!
# 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---: no halt in the first 10^4000 steps

80,000 rounds of the proved run, with exact integers.  About 6 minutes with compiled code loaded (`check_long.sh`),
so this file is not in `check.sh`.
-/

namespace H18251

open TM

theorem blank_runs_long : ∃ c, steps (10 ^ 4000) init = some c :=
  count_sound 1000000 .A 80000 (by native_decide)

end H18251
