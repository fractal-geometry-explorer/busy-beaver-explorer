import Jump

/-! 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---: no halt in the first 10^2500 steps (`Jump.lean`), checked by `check_long.sh` with compiled code loaded. -/

namespace H16609

open TM

theorem twin_long : ∃ c, TM.steps trans (10 ^ 2500) (blankCfg .A) = some c := twin_run (f := 10 ^ 7) (by native_decide)

end H16609
