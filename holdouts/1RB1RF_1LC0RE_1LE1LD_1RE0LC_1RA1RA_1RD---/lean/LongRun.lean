import Stream

/-! No halt for a long time: the stream program, compiled code. -/

namespace H27795

/-- No halt in the first `2 ^ 8000` steps. -/
theorem runs_far : ∃ c, steps (2 ^ 8000) init = some c := runs_of_reaches (w := 6) (K := 12) (by native_decide)

end H27795
