import Jump

/-! 1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---: no halt in the first 10^2500 steps (`Jump.lean`), checked by `check_long.sh` with compiled code loaded. -/

namespace H16609

open TM

theorem solid_long : ∃ c, TM.steps solid (10 ^ 2500) (blankCfg .A) = some c := solid_run (f := 10 ^ 7) (by native_decide)

end H16609
