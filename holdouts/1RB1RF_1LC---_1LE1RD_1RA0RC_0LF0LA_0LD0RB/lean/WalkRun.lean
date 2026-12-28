import Walk

/-!
# 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB: no halt in the first `10^50,000,000` steps

The left-end map followed from the epoch after 46 leaps, `D(3, 292)`, many epochs at once (`Walk.lean`), by `native_decide` with compiled code
(`check_walk.sh`, 18 minutes).
-/

namespace H132148

open TM

theorem no_halt_walk : ∃ c, steps (10 ^ 50000000) init = some c :=
  no_halt_of_far (N := 46) (B := 83048300) (f := 4000) (by native_decide)

end H132148

#print axioms H132148.no_halt_walk
