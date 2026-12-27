import Game

/-!
# 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---: a long run without a halt, by Lean's kernel
-/

namespace H3006

/-- No halt in the first 10^60 steps, by Lean's kernel alone. -/
theorem no_halt_60 : ∃ x, steps (10 ^ 60) init = some x := runs (f := 20000) (by decide +kernel)

end H3006
