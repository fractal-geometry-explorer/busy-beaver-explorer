import GroupBounds

/-! # 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---: no halt in the first 10^5000 steps

Checked by `check_far.sh`, about 5 minutes. -/

namespace H162730

open TM

set_option exponentiation.threshold 6000 in
set_option maxHeartbeats 0 in
theorem B_5000 : ∃ c, TM.steps transB (10 ^ 5000) (blankCfg .A) = some c :=
  stepsB (no_halt_pow (e := 2500) (n := 10 ^ 12) (by native_decide))

end H162730

#print axioms H162730.B_5000
