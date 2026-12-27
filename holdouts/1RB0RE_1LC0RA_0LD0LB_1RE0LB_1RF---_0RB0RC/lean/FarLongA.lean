import Far

/-!
# 1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC: no halt in the first 10^250000 steps

4,000,000 rounds of the proved walk, with exact integers.  About 2 minutes with compiled code loaded (`check_long.sh`),
so this file is not in `check.sh`.
-/

namespace H98520

open TM

theorem blank_runs_long : ∃ c, steps (10 ^ 250000) init = some c :=
  count_sound 4000000 (by native_decide)

end H98520
