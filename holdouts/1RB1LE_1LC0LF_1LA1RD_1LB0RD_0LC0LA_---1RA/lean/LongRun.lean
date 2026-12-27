import Runs

/-! A long run of the simulator of `Runs.lean` from blank tape, by compiled code (see `check_long.sh`).  Hand-written. -/

namespace H5088

open TM

set_option exponentiation.threshold 45000 in
/-- No halt in the first `2^44592` steps (more than `10^13423`). -/
theorem runs_far : ∃ c, steps (2 ^ 44592) init = some c :=
  runs_of_reaches2 (k := 11266000) (by native_decide)

end H5088
