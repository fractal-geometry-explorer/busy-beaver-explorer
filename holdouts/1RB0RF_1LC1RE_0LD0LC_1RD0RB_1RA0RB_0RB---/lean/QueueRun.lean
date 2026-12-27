import Queue
/-!
# 600,000 rounds, by the queue of gaps

The run of `Queue.lean`, evaluated by compiled code (6 minutes).  Not in `check.sh`: `lean/check_queue.sh`.
-/

namespace H114477.RoundMap

open TM

theorem queue_native : far 600000 274000000 = true := by native_decide

/-- No halt in the first `2^274000000` steps (more than 10^82,480,000). -/
theorem far_queue_native : ∃ c, steps (2 ^ 274000000) init = some c := runs_of_far (by decide +kernel) queue_native

end H114477.RoundMap
#print axioms H114477.RoundMap.far_queue_native
