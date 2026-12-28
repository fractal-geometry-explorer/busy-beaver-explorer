import Walk

/-!
# 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: no halt in the first `10^50,000,000` steps

The phase map followed from `A [7]`, 10,005 steps one by one and then many at once (`Walk.lean`), by `native_decide` with compiled code
(`check_walk.sh`, 14 minutes).
-/

namespace H4905.Walk

open TM

theorem no_halt_walk : ∀ t, t ≤ 10 ^ 50000000 → ∃ c, steps t init = some c :=
  far_sound (B := 166200000) (m := 10005) (f := 4000) (by native_decide)

end H4905.Walk

#print axioms H4905.Walk.no_halt_walk
