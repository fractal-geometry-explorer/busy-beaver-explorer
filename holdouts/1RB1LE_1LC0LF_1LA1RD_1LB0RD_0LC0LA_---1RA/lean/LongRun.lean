import Runs

/-! A long run from blank tape by the compiled program of `TM/DigitWord.lean` (see `check_long.sh`).  Hand-written. -/

namespace H5088

open TM

/-- No halt in the first `2^817512` steps (more than `10^246095`). -/
theorem runs_far : ∃ c, steps (2 ^ 817512) init = some c :=
  runs_of_reaches (k := 70) (T := 817512) (by native_decide)

end H5088
