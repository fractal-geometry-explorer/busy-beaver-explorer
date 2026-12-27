import Jump

/-! 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---: no halt in the first 10^2500 steps (`Jump.lean`), checked by `check_long.sh` with compiled code loaded. -/

namespace H16609

open TM

theorem drain_long : ∃ c, TM.steps drain (10 ^ 2500) (blankCfg .A) = some c := drain_run (f := 10 ^ 7) (by native_decide)

end H16609
