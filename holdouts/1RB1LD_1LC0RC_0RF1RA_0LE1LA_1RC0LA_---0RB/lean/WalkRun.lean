import Walk

/-!
# 1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB: no halt in the first `10^10,000,000` steps

The event map followed from the first anchor, 30,000 events one by one and then many at once (`Walk.lean`), by `native_decide` with
compiled code (`check_walk.sh`, 20 minutes).
-/

namespace H170561.Walk

open TM

theorem no_halt_walk : ∀ t, t ≤ 10 ^ 10000000 → ∃ c, steps t init = some c :=
  far_sound (B := 33220000) (m := 30000) (f := 3000) (by native_decide)

end H170561.Walk

#print axioms H170561.Walk.no_halt_walk
