import Jump

/-!
# 1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC: no halt in the first `10^50,000,000` steps

The map followed from `C(0, 2, 0)`, 602 steps one by one and then many at once (`Jump.lean`), by `native_decide` with compiled code
(`check_jump.sh`, 13 minutes).
-/

namespace H135376.Jump

open TM

theorem no_halt_jump : ∀ t, t ≤ 10 ^ 50000000 → ∃ c, steps t init = some c :=
  far_sound (B := 166200000) (m := 602) (f := 2000) (by native_decide)

end H135376.Jump

#print axioms H135376.Jump.no_halt_jump
