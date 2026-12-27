import RoundsNum

/-!
# 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA: no halt in the first 10^189,076,000 steps

`16 * 2^25 = 2^29` rounds of the proved map from blank tape, by halving (`fast` in `RoundsFast.lean`), evaluated by
`native_decide` with compiled code loaded (`check_long.sh`).
-/

namespace H174634

/-- The first `2^29` rounds do not halt, the counter is then at least 268,000,000, and the next one passes step `10^189,076,000`. -/
theorem rounds_long : (∃ n c, go (16 * 2 ^ 25) 0 0 = some (n, c) ∧ 268000000 ≤ c) ∧
    ∃ d, steps longN init = some d :=
  no_halt_of_fast (by native_decide : longOK = true)

end H174634
