import GroupBounds

/-! # 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---: no halt in the first 10^5000 steps

Checked by `check_far.sh`, about 5 minutes. -/

namespace H162730

open TM

set_option exponentiation.threshold 6000 in
set_option maxHeartbeats 0 in
theorem A_5000 : ∃ c, steps (10 ^ 5000) init = some c :=
  no_halt_pow (e := 2500) (n := 10 ^ 12) (by native_decide)

end H162730

#print axioms H162730.A_5000
