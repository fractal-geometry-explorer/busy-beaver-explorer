import Far

/-!
# 1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB: a long run

7,500,000 rebuilds with compiled code (`check_long.sh`, 8 minutes, 2 GB of memory), then one more whose
countdown alone is at least 2^1,000,000,000 steps.
-/

namespace H49767

open TM

theorem far_native : far 7500000 1000000000 = true := by native_decide

/-- **No halt in the first `2^1000000000` steps from blank tape.** -/
theorem no_halt_long : ∃ c, steps (2 ^ 1000000000) init = some c := runs_of_far far_native

end H49767

#print axioms H49767.no_halt_long
