import Stream

/-! No halt for a long time: the stream program, compiled code. -/

namespace H125234

/-- No halt in the first `2 ^ 6000` steps. -/
theorem runs_far : ∃ c, steps (2 ^ 6000) init = some c := runs_of_reaches (w := 6) (K := 6) (by native_decide)

end H125234
