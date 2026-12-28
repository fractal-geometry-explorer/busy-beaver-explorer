import Far

/-!
# 1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB: no halt in the first 10^250000 steps

4,000,000 rounds of the proved walk, with exact integers.  About 2 minutes with compiled code loaded (`check_long.sh`),
so this file is not in `check.sh`.
-/

namespace H98520

open TM

theorem blank_runs_long2 : ∃ c, TM.steps sib2 (10 ^ 250000) (blankCfg .A) = some c :=
  count_sound2 4000000 (by native_decide)

end H98520
