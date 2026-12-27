import CountRun

/-!
# 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA: 10^143 steps without a halt

1.287 billion moves of the simulator of `CountRun.lean`, up to the epoch in which the counter has 238 digits and counts
to its maximum, evaluated with `native_decide`.  Check with `check_long.sh`, which loads compiled code (about 2 minutes).
-/

namespace H7846

/-- The machine runs at least 10^143 steps from blank tape without a halt. -/
theorem blank_runs_long : ∃ c, steps (10 ^ 143) init = some c :=
  count_sound 1287000000 (by native_decide)

end H7846
