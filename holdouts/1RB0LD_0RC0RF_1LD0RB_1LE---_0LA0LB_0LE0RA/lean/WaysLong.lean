import BlockWays

/-!
# 1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA: no halt in the first 10^10000 steps

The run in blocks of 8 cells of `tools/lean/TM/Ways.lean`, evaluated by `native_decide` with compiled code loaded: `check_ways.sh`.
Written by `holdouts/ways_deep.py`.
-/

namespace H163738

open TM TM.Ways

/-- **No halt in the first 10^10000 steps from blank tape.** -/
theorem no_halt_ways : ∃ c, steps waysN init = some c := no_halt codes (by decide) (by native_decide : waysRun = true)

end H163738
