import Queue
/-!
# 350,000 rounds, by the queue of gaps

The run of `Queue.lean`, from the state after 128 rounds, evaluated by compiled code (2.5 minutes, 5.3 GB).  Not in `check.sh`:
`lean/check_queue.sh`.
-/

namespace H114206.RoundMap

open TM

theorem queue_native : far 350000 91000000 = true := by native_decide

/-- No halt in the first `2^91000000` steps (more than 10^27,390,000). -/
theorem far_queue_native : ∃ c, steps (2 ^ 91000000) init = some c := runs_of_far (by decide +kernel) queue_native

end H114206.RoundMap
#print axioms H114206.RoundMap.far_queue_native
