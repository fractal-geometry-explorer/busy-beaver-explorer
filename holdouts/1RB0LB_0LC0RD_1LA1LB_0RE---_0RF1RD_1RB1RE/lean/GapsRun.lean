import Gaps

/-!
# 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE: no halt in the first 10^55 steps

Evaluated by `native_decide` with compiled code loaded (`check_gaps.sh`).
-/

namespace H37222

open TM

theorem gaps_run : gaps (10 ^ 55) = true := by native_decide

/-- **The machine makes 10^55 steps from blank tape without a halt.** -/
theorem no_halt_55 : ∃ c, steps (10 ^ 55) init = some c := gaps_sound gaps_run

end H37222
