import Span

/-!
# 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---: no halt in the first 10^27 steps

Evaluated by `native_decide` with compiled code loaded (`check_spans.sh`).
-/

namespace H152108

open TM

theorem spans_run : spans (10 ^ 27) = true := by native_decide

/-- **The machine makes 10^27 steps from blank tape without a halt.** -/
theorem no_halt_27 : ∃ c, steps (10 ^ 27) init = some c := spans_sound spans_run

end H152108
