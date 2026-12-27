import Epochs

/-! The long run of `Epochs.lean`: 4,300,000 times `mv` from the visit at step 423.  Checked with compiled code by
`check_long.sh` (about six minutes); not part of `check.sh`. -/

namespace H175628

/-- **No halt in the first 10^506,000 steps.** -/
theorem no_halt_long : ∃ c, steps (10 ^ 506000) init = some c := runs_ok (K := 4300000) (by native_decide)

end H175628
