import Queue
/-!
# 131,000,000 rounds, by the queue of gaps

The run of `Queue.lean`, evaluated by compiled code (3 minutes).  Not in `check.sh`: `lean/check_queue.sh`.
-/

namespace H98225.RoundMap

open TM

theorem queue_native : far 131000000 664400000 = true := by native_decide

/-- No halt in the first `2^664400000` steps (more than 10^200,000,000). -/
theorem far_queue_native : ∃ c, steps (2 ^ 664400000) init = some c := runs_of_far (by decide +kernel) queue_native

end H98225.RoundMap
#print axioms H98225.RoundMap.far_queue_native
