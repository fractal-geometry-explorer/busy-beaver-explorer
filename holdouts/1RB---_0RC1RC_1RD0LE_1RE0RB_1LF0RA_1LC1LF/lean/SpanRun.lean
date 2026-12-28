import Span

/-!
# 1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF: no halt in the first 10^35 steps

Evaluated by `native_decide` with compiled code loaded (`check_spans.sh`).
-/

namespace H168752

open TM

theorem spans_run : spans (10 ^ 35) = true := by native_decide

/-- **The machine makes 10^35 steps from blank tape without a halt.** -/
theorem no_halt_35 : ∃ c, steps (10 ^ 35) init = some c := spans_sound spans_run

end H168752
