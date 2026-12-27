import Jump

/-!
# 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: no halt in the first `10^50,000,000` steps

The stack map followed from `A(103)`, 609 rounds one by one and then many at once (`Jump.lean`), by `native_decide` with compiled code
(`check_jump.sh`, 11 minutes).
-/

namespace H55875.Jump

open TM

theorem no_halt_jump : ∀ t, t ≤ 10 ^ 50000000 → ∃ c, steps t init = some c :=
  far_sound (B := 166200000) (m := 609) (f := 2000) (by native_decide)

end H55875.Jump

#print axioms H55875.Jump.no_halt_jump
