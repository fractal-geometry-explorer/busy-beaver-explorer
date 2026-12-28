import Queue
/-!
# 99,000,000 rounds, by the queue of gaps

The run of `Queue.lean`, evaluated by compiled code (4 minutes).  Not in `check.sh`: `lean/check_queue.sh`.
-/

namespace H67116.RoundMap

open TM

theorem queue_native : far 99000000 997000000 = true := by native_decide

/-- No halt in the first `2^997000000` steps (more than 10^300,000,000). -/
theorem far_queue_native : ∃ c, steps (2 ^ 997000000) init = some c := runs_of_far (by decide +kernel) queue_native

end H67116.RoundMap
#print axioms H67116.RoundMap.far_queue_native
