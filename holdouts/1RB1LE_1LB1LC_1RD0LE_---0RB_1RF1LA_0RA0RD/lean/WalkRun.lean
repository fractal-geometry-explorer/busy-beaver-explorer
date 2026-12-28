import Walk

/-!
# 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD: no halt in the first `10^50,000,000` steps

DeepMind's map followed from its start, 10,000 steps of `J` one by one and then many at once (`Walk.lean`), by `native_decide` with
compiled code (`check_walk.sh`, 14 minutes).
-/

namespace H25239.Walk

open TM

theorem no_halt_walk : ∀ t, t ≤ 10 ^ 50000000 → ∃ c, steps t init = some c :=
  far_sound (B := 166200000) (m := 10000) (f := 4000) (by native_decide)

end H25239.Walk

#print axioms H25239.Walk.no_halt_walk
