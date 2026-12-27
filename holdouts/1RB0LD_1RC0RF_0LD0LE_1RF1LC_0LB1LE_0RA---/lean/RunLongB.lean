import Run

/-!
# 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF: no halt in the first 10^4000 steps

80,000 rounds of the proved run, with exact integers.  About 6 minutes with compiled code loaded (`check_long.sh`),
so this file is not in `check.sh`.
-/

namespace H18251

open TM

theorem blank_runs_long1 : ∃ c, TM.steps sib1 (10 ^ 4000) (blankCfg .A) = some c :=
  count_sound1 1000000 80000 (by native_decide)

end H18251
