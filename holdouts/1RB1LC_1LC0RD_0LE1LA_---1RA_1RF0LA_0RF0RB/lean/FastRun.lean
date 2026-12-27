import FastMap

/-! A long run of the accelerated block map from blank tape, by compiled code.  Hand-written. -/

namespace H96840

/-- No halt in the first `10^8000` steps. -/
theorem runs_native : ∃ c, steps (10 ^ 8000) init = some c := runs_of_reaches (k := 5000000) (by native_decide)

end H96840
