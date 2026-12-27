import Jump

/-! 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---: no halt in the first 10^2500 steps (`Jump.lean`), checked by `check_long.sh` with compiled code loaded. -/

namespace H16609

open TM

theorem sweep_long : ∃ c, TM.steps sweep (10 ^ 2500) (blankCfg .A) = some c := sweep_run (f := 10 ^ 7) (by native_decide)

end H16609
