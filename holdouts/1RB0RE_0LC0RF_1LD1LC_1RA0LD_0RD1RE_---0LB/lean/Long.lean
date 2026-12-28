import Levels

/-!
# 10^1000 steps from blank tape without a halt

Evaluated with `native_decide` on the program proved right in `Levels.lean`; `check_long.sh` loads compiled code for it.
-/

namespace H180438

open TM

/-- `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` -/
theorem runs_1e1000 : ∃ c, steps (10 ^ 1000) init = some c :=
  long_sound (by native_decide : long .A (10 ^ 1000) = true)
#print axioms runs_1e1000

end H180438
