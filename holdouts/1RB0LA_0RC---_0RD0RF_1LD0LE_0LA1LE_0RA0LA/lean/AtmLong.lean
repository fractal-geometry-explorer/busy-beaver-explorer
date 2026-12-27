import AtmSteps

/-! The long run of `AtmSteps.lean`: 1,000,000,000 moves of `fast` from the third round start, all inside the rules.
Checked with compiled code by `check_long.sh` (about five minutes); not part of `check.sh`. -/

namespace H97059

open TM

/-- **No halt in the first 10^25 steps.** -/
theorem no_halt_long : ∃ c, steps (10 ^ 25) init = some c := runs_ok (K := 1000000000) (by native_decide)

end H97059
