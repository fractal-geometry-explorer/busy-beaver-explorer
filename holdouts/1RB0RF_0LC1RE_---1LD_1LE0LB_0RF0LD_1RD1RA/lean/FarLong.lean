import Far

/-! The long run of `Far.lean`: 3,650,000 rounds of the stack map from A(103).  Checked with compiled code by `check_long.sh`
(about nine minutes); not part of `check.sh`. -/

namespace H55875

/-- **No halt in the first 10^300,000 steps.** -/
theorem no_halt_long : ∀ t, t ≤ 10 ^ 300000 → ∃ c, steps t init = some c := far_ok (K := 3650000) (by native_decide)

end H55875
