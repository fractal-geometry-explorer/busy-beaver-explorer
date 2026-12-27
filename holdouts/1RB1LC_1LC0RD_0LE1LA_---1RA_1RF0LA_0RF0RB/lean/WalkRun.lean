import Walk

/-!
# 1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB: no halt in the first `10^10,000,000` steps

The block map followed from blank tape, 40,000 moves one by one and then many at once (`Walk.lean`), by `native_decide` with compiled code
(`check_walk.sh`, 16 minutes).
-/

namespace H96840.Walk

open TM

theorem no_halt_walk : ∀ t, t ≤ 10 ^ 10000000 → ∃ c, steps t init = some c :=
  far_sound (B := 33220000) (m := 40000) (f := 3000) (by native_decide)

end H96840.Walk

#print axioms H96840.Walk.no_halt_walk
