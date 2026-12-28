import MemoRun

/-!
# 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC: no halt in the first `10^14` steps

10.1 billion moves of the run that remembers, with compiled code (`native_decide`, `check_far.sh`).
-/

namespace H106785

open TM

set_option maxHeartbeats 0 in
theorem far_native : far 10100000000 (10 ^ 14) = true := by native_decide

/-- **The machine does not halt in the first `10^14` steps from blank tape.** -/
theorem no_halt_far : ∃ c, steps (10 ^ 14) init = some c := runs_of_far far_native

end H106785

#print axioms H106785.no_halt_far
