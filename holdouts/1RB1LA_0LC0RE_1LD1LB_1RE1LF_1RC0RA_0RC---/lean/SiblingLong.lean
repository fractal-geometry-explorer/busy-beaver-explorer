import Sibling

/-!
# 1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA: no halt in the first 10^6000 steps

110,000 rounds of the proved run (`count_sib`).  About 9 minutes with compiled code loaded (`check_long.sh`), so this
file is not in `check.sh`.
-/

namespace H159355

open TM

theorem sib_runs_long : ∃ c, TM.steps sib (10 ^ 6000) (blankCfg .A) = some c :=
  count_sib 348 110000 (by native_decide)

end H159355
