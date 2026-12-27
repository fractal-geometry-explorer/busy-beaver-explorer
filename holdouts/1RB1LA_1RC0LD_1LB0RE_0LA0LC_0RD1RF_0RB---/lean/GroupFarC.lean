import GroupBounds

/-! # 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---: no halt in the first 10^5000 steps

Checked by `check_far.sh`, about 5 minutes. -/

namespace H162730

open TM

set_option exponentiation.threshold 6000 in
set_option maxHeartbeats 0 in
theorem C_5000 : ∃ c, TM.steps transC (10 ^ 5000) (blankCfg .A) = some c :=
  stepsC (no_halt_pow (e := 2500) (n := 10 ^ 12) (by native_decide))

end H162730

#print axioms H162730.C_5000
