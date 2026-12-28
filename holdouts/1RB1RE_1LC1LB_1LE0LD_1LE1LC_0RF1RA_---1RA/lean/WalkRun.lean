import Walk

/-!
# 1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA: no halt in the first `10^100,000,000` steps

338 moves of `Epochs.lean` one by one, then many epochs at once (`Walk.lean`), by `native_decide` with compiled code (`check_walk.sh`,
3 minutes); not part of `check.sh`.
-/

namespace H175628

open TM

theorem no_halt_walk : ∃ c, steps (10 ^ 100000000) init = some c :=
  no_halt_of_far (K := 338) (f := 4000) (B := 166100000) (by native_decide)

end H175628

#print axioms H175628.no_halt_walk
