import Far

/-!
# 1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---: a long run

200 million rebuilds with compiled code (`check_long.sh`, 5 minutes, 5 GB of memory), then on to an even N, whose ticks alone are at
least 2^1,700,000,000 steps.
-/

namespace H163594

open TM

theorem far_native : far 200000000 1700000000 = true := by native_decide

/-- **No halt in the first `2^1700000000` steps from blank tape.** -/
theorem no_halt_long : ∃ c, steps (2 ^ 1700000000) init = some c := runs_of_far far_native

end H163594

#print axioms H163594.no_halt_long
