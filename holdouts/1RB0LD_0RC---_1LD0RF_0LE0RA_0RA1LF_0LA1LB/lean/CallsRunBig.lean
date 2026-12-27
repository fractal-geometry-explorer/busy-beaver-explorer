import Calls

/-! The simulator of `Calls.lean` from blank tape, a run of some minutes (`check_big.sh`).  Hand-written. -/

namespace D1_0RA

open TM

/-- No halt in the first `10^300` steps, by compiled code. -/
theorem runs_calls_big : ∃ c, steps (10 ^ 300) init = some c :=
  runs_of_far (k := 10 ^ 9) (by native_decide)

end D1_0RA
