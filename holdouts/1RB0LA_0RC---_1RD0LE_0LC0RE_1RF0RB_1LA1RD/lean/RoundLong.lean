import RoundRun

/-!
# 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD: 10^10000 steps without a halt

The first 16,700 rounds by the simulator of `RoundRun.lean`, evaluated with `native_decide`. Check with
`check_long.sh`, which loads compiled code (about 3 minutes).
-/

namespace H3919

/-- The machine runs at least 10^10000 steps from blank tape without a halt. -/
theorem blank_runs_long : ∃ c, steps (10 ^ 10000) init = some c :=
  count_sound 16700 (by native_decide)

end H3919
