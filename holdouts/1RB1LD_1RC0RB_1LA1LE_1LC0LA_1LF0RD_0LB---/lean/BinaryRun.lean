import Binary

/-! The simulator of `Binary.lean` from blank tape.  Hand-written. -/

namespace H70273

open TM

/-- No halt in the first `2^20000` steps, by compiled code. -/
theorem runs_binary : ∃ c, steps (2 ^ 20000) init = some c :=
  runs_of_far (k := 10 ^ 9) (by native_decide)

end H70273
