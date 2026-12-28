import Queue
/-!
# 5,710,170 rounds, by the queue of gaps

The run of `Queue.lean`, evaluated by compiled code (3 minutes).  Not in `check.sh`: `lean/check_queue.sh`.
-/

namespace H152797.RoundMap

open TM

theorem queue_native : far 5710170 398700000 = true := by native_decide

/-- No halt in the first `2^398700000` steps (more than 10^120,000,000). -/
theorem far_queue_native : ∃ c, steps (2 ^ 398700000) init = some c := runs_of_far (by decide +kernel) queue_native

end H152797.RoundMap
#print axioms H152797.RoundMap.far_queue_native
