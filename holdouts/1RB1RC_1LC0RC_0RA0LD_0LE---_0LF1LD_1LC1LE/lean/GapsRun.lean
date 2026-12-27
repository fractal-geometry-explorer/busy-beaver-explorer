import Gaps

/-!
# 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE: no halt in the first 10^70 steps

Evaluated by `native_decide` with compiled code loaded (`check_gaps.sh`).
-/

namespace H34590

open TM

theorem gaps_run : gaps (10 ^ 70) = true := by native_decide

/-- **The machine makes 10^70 steps from blank tape without a halt.** -/
theorem no_halt_70 : ∃ c, steps (10 ^ 70) init = some c := gaps_sound gaps_run

end H34590
