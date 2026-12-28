import BlockWays

/-!
# 1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD: no halt in the first 10^10000 steps

The run in blocks of 8 cells of `tools/lean/TM/Ways.lean`, evaluated by `native_decide` with compiled code loaded: `check_ways.sh`.
Written by `holdouts/ways_deep.py`.
-/

namespace H100726

open TM TM.Ways

/-- **No halt in the first 10^10000 steps from blank tape.** -/
theorem no_halt_ways : ∃ c, steps waysN init = some c := no_halt codes (by decide) (by native_decide : waysRun = true)

end H100726
