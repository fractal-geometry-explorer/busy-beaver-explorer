import QueueRun

/-!
# 1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD: 200 million rounds

The round map run with a queue, with compiled code (`native_decide`, `check_far.sh`).
-/

namespace H140108

open TM

set_option maxHeartbeats 0 in
theorem far_native : far 200000000 1019000000 = true := by native_decide

/-- **The machine does not halt in the first `2^1019000000` steps from blank tape.** -/
theorem no_halt_far : ∃ s c, 2 ^ 1019000000 ≤ s ∧ steps s init = some c := runs_of_far far_native

end H140108

#print axioms H140108.no_halt_far
