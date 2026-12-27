import ListFast

/-! The long run of `ListFast.lean`: 2,000,000,000 times `mv` from the runs 3, 3 (step 33), without a halt.  Checked with
compiled code by `check_long.sh` (about eight minutes); not part of `check.sh`. -/

namespace H25624

open TM

/-- **No halt in the first 10^25 steps.** -/
theorem no_halt_long : ∃ c, steps (10 ^ 25) init = some c := runs_ok (K := 2000000000) (by native_decide)

end H25624
