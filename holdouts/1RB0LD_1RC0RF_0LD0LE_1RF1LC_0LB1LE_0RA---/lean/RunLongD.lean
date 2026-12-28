import Run

/-!
# 1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF: no halt in the first 10^4000 steps

80,000 rounds of the proved run, with exact integers.  About 6 minutes with compiled code loaded (`check_long.sh`),
so this file is not in `check.sh`.
-/

namespace H18251

open TM

theorem blank_runs_long2 : ∃ c, TM.steps sib2 (10 ^ 4000) (blankCfg .A) = some c :=
  count_sound2 1000000 80000 (by native_decide)

end H18251
