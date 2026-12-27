import Span

/-!
# 1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---: no halt in the first 10^14 steps

Evaluated by `native_decide` with compiled code loaded (`check_spans.sh`).
-/

namespace BB6e

open TM

theorem spans_run : spans (10 ^ 14) = true := by native_decide

/-- **The machine makes 10^14 steps from blank tape without a halt.** -/
theorem no_halt_14 : ∃ c, steps (10 ^ 14) init = some c := spans_sound spans_run

end BB6e
