import LossBound

/-! The real run comes to a visit where the block is longer than 3/11 of the left part and 1000 cells.  Checked by `check_long.sh`
(compiled code). -/

namespace H8646

open TM

/-- If the bound is true, the machine never halts from blank tape: it applies after 362,926,447 moves (2.2·10^10 steps). -/
theorem never_halts_of_loss_bound (H : LossBound) : ¬ HaltsFromBlank := fun h =>
  longAt_spec H 362926447 true 3 (.ones 0 .nil) (.run 6 (.ones 0 (.run 4 .nil))) (by native_decide)
    (halts_of_reach (ReachGe.of_steps trans start_spec) h)

end H8646
