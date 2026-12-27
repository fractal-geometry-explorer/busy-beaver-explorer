import Plane

/-! # 2^28 rounds of the walk, evaluated by compiled code (6 minutes, `check_big.sh`) -/

namespace H279

theorem far24 : far 24 216900000 = true := by native_decide

/-- **No halting event among the first 268,435,518, and no halt in the first `2^216900000 > 10^65293406` steps.** -/
theorem no_halt_long : (∀ n, n ≤ 268435518 → TM.orbit next s0 n ≠ none) ∧ ∃ c, steps (2 ^ 216900000) init = some c :=
  far_sound far24 (by decide) (by decide)

end H279
