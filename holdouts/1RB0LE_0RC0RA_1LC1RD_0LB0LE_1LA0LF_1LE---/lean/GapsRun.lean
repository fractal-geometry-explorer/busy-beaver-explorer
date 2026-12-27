import Gaps

/-!
# 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---: no halt in the first 10^55 steps

Evaluated by `native_decide` with compiled code loaded (`check_gaps.sh`).
-/

namespace H59397

open TM

theorem gaps_run : gaps (10 ^ 55) = true := by native_decide

/-- **The machine makes 10^55 steps from blank tape without a halt.** -/
theorem no_halt_55 : ∃ c, steps (10 ^ 55) init = some c := gaps_sound gaps_run

end H59397
