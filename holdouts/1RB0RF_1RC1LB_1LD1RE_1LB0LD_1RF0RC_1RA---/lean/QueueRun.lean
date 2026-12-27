import Queue

/-!
# 1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---: 300,000,000 rebuilds on the queue

By `native_decide` (trusts Lean's compiler), about 3 minutes and 7 GB.  Check it with compiled code loaded:
`lean/check_queue.sh`.
-/

namespace H95121

open TM

theorem queue_native : farQ 299999999 2567000000 = true := by native_decide

/-- No halt in the first `2^2567000000` steps (more than 10^772,000,000). -/
theorem far_queue_native : ∃ c, steps (2 ^ 2567000000) init = some c := far_queue queue_native

end H95121
#print axioms H95121.far_queue_native
