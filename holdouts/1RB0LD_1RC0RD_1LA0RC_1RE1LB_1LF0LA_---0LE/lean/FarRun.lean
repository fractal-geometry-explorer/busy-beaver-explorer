import MemoRun

/-!
# 1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE: no halt in the first `10^15` steps

5.6 billion moves of the run that remembers, with compiled code (`native_decide`, `check_far.sh`).
-/

namespace H64598

open TM

set_option maxHeartbeats 0 in
theorem far_native : far 5600000000 (10 ^ 15) = true := by native_decide

/-- **The machine does not halt in the first `10^15` steps from blank tape.** -/
theorem no_halt_far : ∃ c, steps (10 ^ 15) init = some c := runs_of_far far_native

end H64598

#print axioms H64598.no_halt_far
