import Span

/-!
# 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---: no halt in the first 10^27 steps

Evaluated by `native_decide` with compiled code loaded (`check_spans.sh`).
-/

namespace H12600

open TM

theorem spans_run : spans (10 ^ 27) = true := by native_decide

/-- **The machine makes 10^27 steps from blank tape without a halt.** -/
theorem no_halt_27 : ∃ c, steps (10 ^ 27) init = some c := spans_sound spans_run

end H12600
