import Binary

/-! The simulator of `Binary.lean` from blank tape, a run of some minutes (`check_big.sh`).  Hand-written. -/

namespace H70273

open TM

/-- No halt in the first `2^100000` steps, by compiled code. -/
theorem runs_binary_big : ∃ c, steps (2 ^ 100000) init = some c :=
  runs_of_far (k := 10 ^ 9) (by native_decide)

end H70273
