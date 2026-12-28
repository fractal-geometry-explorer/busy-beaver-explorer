import FuelRun

/-!
# 1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE: 10^7000 steps without a halt

51 million moves of the simulator of `FuelRun.lean`, evaluated with `native_decide`. Check with `check_long.sh`,
which loads compiled code (about 3 minutes).
-/

namespace H41677

/-- The machine runs at least 10^7000 steps from blank tape without a halt. -/
theorem blank_runs_long : ∃ c, steps (10 ^ 7000) init = some c :=
  count_sound 51000000 (by native_decide)

end H41677
