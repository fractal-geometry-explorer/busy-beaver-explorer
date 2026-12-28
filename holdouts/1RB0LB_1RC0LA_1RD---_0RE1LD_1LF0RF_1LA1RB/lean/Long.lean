import Jump

/-!
# 10^100 steps from blank tape without a halt

Evaluated with `native_decide` on the program proved right in `Jump.lean`; `check_long.sh` loads compiled code for it.
-/

namespace H3389

open TM

/-- `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` -/
theorem runs_1e100 : ∃ c, steps (10 ^ 100) init = some c := long_sound (by native_decide : long .A (10 ^ 100) = true)
#print axioms runs_1e100

end H3389
