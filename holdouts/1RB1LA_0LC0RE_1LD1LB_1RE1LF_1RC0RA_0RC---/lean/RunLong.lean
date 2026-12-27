import Run

/-!
# 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---: no halt in the first 10^6000 steps

110,000 rounds of the proved run, with exact integers.  About 9 minutes with compiled code loaded (`check_long.sh`), so
this file is not in `check.sh`.
-/

namespace H159355

open TM

theorem blank_runs_long : ∃ c, steps (10 ^ 6000) init = some c :=
  count_sound .A 49 110000 (by native_decide)

end H159355
