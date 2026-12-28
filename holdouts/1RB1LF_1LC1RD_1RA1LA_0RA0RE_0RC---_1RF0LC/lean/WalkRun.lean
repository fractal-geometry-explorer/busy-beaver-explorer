import Walk

/-!
# 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC: no halt in the first `10^100,000,000` steps

2,000 steps of the model one by one, then many steps at once (`Walk.lean`).  Evaluated by `native_decide` with compiled code
(`check_walk.sh`, 6 minutes); not part of `check.sh`.
-/

namespace H3292

open TM

theorem no_halt_walk : ∀ t, t ≤ 10 ^ 100000000 → ∃ c, steps t init = some c :=
  H3292.main_walk (K := 2000) (gap := 62) (f := 4000) (B := 332200000) (by native_decide)

end H3292

#print axioms H3292.no_halt_walk
