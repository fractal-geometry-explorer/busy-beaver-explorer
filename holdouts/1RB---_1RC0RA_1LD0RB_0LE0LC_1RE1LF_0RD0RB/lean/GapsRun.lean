import Gaps

/-!
# 1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB: no halt in the first 10^60 steps

Evaluated by `native_decide` with compiled code loaded (`check_gaps.sh`).
-/

namespace H108865

open TM

theorem gaps_run : gaps (10 ^ 60) = true := by native_decide

/-- **The machine makes 10^60 steps from blank tape without a halt.** -/
theorem no_halt_60 : ∃ c, steps (10 ^ 60) init = some c := gaps_sound gaps_run

end H108865
