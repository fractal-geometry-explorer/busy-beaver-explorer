import CountRun

/-!
# 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA: 10^165 steps without a halt

2.65 billion moves of the simulator of `CountRun.lean`, evaluated with `native_decide`.  Check with `check_long.sh`,
which loads compiled code (about 4 minutes).
-/

namespace H164904

/-- The machine runs at least 10^165 steps from blank tape without a halt. -/
theorem blank_runs_long : ∃ c, steps (10 ^ 165) init = some c :=
  count_sound 2650000000 (by native_decide)

end H164904
