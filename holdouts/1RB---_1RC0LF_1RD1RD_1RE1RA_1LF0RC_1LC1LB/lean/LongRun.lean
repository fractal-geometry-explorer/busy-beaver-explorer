import Stream

/-! No halt for a long time: the stream program, compiled code. -/

namespace H43527

/-- No halt in the first `2 ^ 4000` steps. -/
theorem runs_far : ∃ c, steps (2 ^ 4000) init = some c := runs_of_reaches (w := 8) (K := 12) (by native_decide)

end H43527
