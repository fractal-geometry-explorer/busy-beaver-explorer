import Queue
/-!
# 100,000,000 rounds, by the queue of gaps

The run of `Queue.lean`, from the state after 32 rounds, evaluated by compiled code (2 minutes, 4.6 GB).  Not in `check.sh`:
`lean/check_queue.sh`.
-/

namespace H150065.RoundMap

open TM

theorem queue_native : far 100000000 856000000 = true := by native_decide

/-- No halt in the first `2^856000000` steps (more than 10^257,000,000). -/
theorem far_queue_native : ∃ c, steps (2 ^ 856000000) init = some c := runs_of_far (by decide) queue_native

end H150065.RoundMap
#print axioms H150065.RoundMap.far_queue_native
