import Walk

/-!
# 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD: no halt in the first `10^50,000,000` steps

The sample map followed from the round start after 86 leaps, many rounds at once (`Walk.lean`), by `native_decide` with compiled code
(`check_walk.sh`, 19 minutes).
-/

namespace H26350

open TM

theorem no_halt_walk : ∃ c, steps (10 ^ 50000000) init = some c :=
  no_halt_of_far (N := 86) (B := 83048300) (f := 4000) (by native_decide)

end H26350

#print axioms H26350.no_halt_walk
