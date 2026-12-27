import Far

/-!
# 1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA: no halt in the first 10^250000 steps

4,000,000 rounds of the proved walk, with exact integers.  About 2 minutes with compiled code loaded (`check_long.sh`),
so this file is not in `check.sh`.
-/

namespace H98520

open TM

theorem blank_runs_long1 : ∃ c, TM.steps sib1 (10 ^ 250000) (blankCfg .A) = some c :=
  count_sound1 4000000 (by native_decide)

end H98520
