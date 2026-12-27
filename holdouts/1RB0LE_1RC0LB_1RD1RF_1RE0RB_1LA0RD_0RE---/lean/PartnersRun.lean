import Partners

/-!
# The two partners of 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---: no halt in 10^2000 steps

Checked with compiled code by `check_game.sh`.
-/

namespace H3006

open TM

/-- No halt of `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` in the first 10^2000 steps. -/
theorem no_haltC : ∃ x, TM.steps transC (10 ^ 2000) (blankCfg .A) = some x :=
  runsC (f := 10 ^ 15) (by native_decide)

/-- No halt of `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---` in the first 10^2000 steps. -/
theorem no_haltE : ∃ x, TM.steps transE (10 ^ 2000) (blankCfg .A) = some x :=
  runsE (f := 10 ^ 15) (by native_decide)

end H3006
