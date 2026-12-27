import EpochRun

/-!
# 1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD: no halt in the first 10^13352000 steps

`16 * 2^20 = 2^24` epochs of the proved epoch map from `(5, T0)`, by halving (`fast` in `EpochFast.lean`), evaluated by
`native_decide` with compiled code loaded (`check_long.sh`).
-/

namespace H89641

/-- The first `2^24` epochs do not halt, and the epoch after them passes step `10^13352000`. -/
theorem epoch_long : (∃ x, iter 1000000 (5, T0) (16 * 2 ^ 20) = .next x) ∧ ∃ c, steps longN init = some c :=
  no_halt_of_fast (by native_decide : longOK = true)

end H89641
