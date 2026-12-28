import Walk

/-!
# 1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA: no halt in the first `10^20,000,000` steps

The closed reset map followed from the block `1^44`, many resets at once (`Walk.lean`), by `native_decide` with compiled code
(`check_walk.sh`, 32 minutes).
-/

namespace H165234

open TM

theorem no_halt_walk : ∃ c, steps (10 ^ 20000000) init = some c :=
  no_halt_of_far (r := 11) (B := 33219300) (n := 4000) (by native_decide)

end H165234

#print axioms H165234.no_halt_walk
