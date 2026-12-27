import FastOk

/-! The long run of the counter model: 55,978,050 moves of `Fast.lean`, about six minutes of compiled code
(`check_fast_long.sh`); not part of `check.sh`. -/

namespace H40361

/-- **No halt in the first 10^2,000 steps** from blank tape. -/
theorem no_halt_long : ∀ t, t ≤ 10 ^ 2000 → ∃ c, steps t init = some c := far_ok (k := 55978050) (by native_decide)

end H40361
