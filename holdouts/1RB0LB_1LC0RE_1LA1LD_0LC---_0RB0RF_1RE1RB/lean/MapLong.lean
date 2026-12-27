import MapNum

/-!
# 1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB: no halt in the first 10^134,151,000 steps

`16 * 2^25 = 2^29` E-steps of the proved map from `E(4, 124)`, by halving (`fast` in `MapFast.lean`), evaluated by
`native_decide` with compiled code loaded (`check_long.sh`).
-/

namespace H48788

/-- The counter stays positive for the first `2^29` E-steps, and the next one passes step `10^134,151,000`. -/
theorem map_long : (∃ a m, go (16 * 2 ^ 25) 4 124 = some (a, m) ∧ 1 ≤ a) ∧ ∃ c, steps longN init = some c :=
  no_halt_of_fast (by native_decide : longOK = true)

end H48788
