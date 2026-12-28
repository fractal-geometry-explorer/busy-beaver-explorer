import QueueRun

/-!
# 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA: 30 million overflows

The map run with a queue from overflow 42 to overflow 30,000,000, where M = 10,723,435,547 (`c/phasefast.cpp` finds the
same M), with compiled code (`native_decide`, `check_far.sh`).  So there is no halt in the first `2^10723000000`
steps.
-/

namespace H132322

open TM

set_option maxHeartbeats 0 in
theorem far_native : far 29999958 10723000000 = true := by native_decide

/-- **No halt in the first `2^10723000000` steps.** -/
theorem no_halt_far : ∀ s, s ≤ 2 ^ 10723000000 → ∃ c, steps s init = some c := runs_of_far far_native

end H132322

#print axioms H132322.no_halt_far
