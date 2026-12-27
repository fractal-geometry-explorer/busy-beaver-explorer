import Far

/-!
# 1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE: a long run

200 million rebuilds with compiled code (`check_long.sh`, 12 minutes, 5 GB of memory), then on to a copy, whose ticks alone are at
least 2^1,000,000,000 steps.
-/

namespace H14216

open TM

theorem far_native : far 200000000 1000000000 = true := by native_decide

/-- **No halt in the first `2^1000000000` steps from blank tape.** -/
theorem no_halt_long : ∃ c, steps (2 ^ 1000000000) init = some c := runs_of_far far_native

end H14216

#print axioms H14216.no_halt_long
