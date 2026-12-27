import Game

/-!
# 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---: no halt in 10^3000 steps

Checked with compiled code by `check_game.sh`.
-/

namespace H3006

/-- No halt in the first 10^3000 steps. -/
theorem no_halt_3000 : ∃ x, steps (10 ^ 3000) init = some x := runs (f := 10 ^ 15) (by native_decide)

end H3006
