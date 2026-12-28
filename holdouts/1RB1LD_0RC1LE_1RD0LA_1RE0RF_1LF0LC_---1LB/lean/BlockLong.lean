import BlockRun

/-!
# 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB: no halt in the first 10^100000 steps

The run of `BlockMap.lean`, evaluated by `native_decide` with compiled code loaded: `check_blocks.sh`.
-/

namespace H180047.BlockMap

/-- **No halt in the first 10^100000 steps from blank tape.** -/
theorem no_halt_far : ∃ c, steps goal init = some c := no_halt (by native_decide : goalRun = true)

end H180047.BlockMap
