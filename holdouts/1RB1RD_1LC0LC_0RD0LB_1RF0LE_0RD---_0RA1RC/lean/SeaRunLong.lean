import SeaRun

/-!
# 1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC: 10^18 steps without a halt

The run of `SeaRun.lean`, taken further.  It takes a while, so `check.sh` leaves it out; `check.sh long` checks it too.
-/

namespace H172963

/-- **10^18 steps from blank tape without a halt**, by compiled evaluation (`native_decide`). -/
theorem blank_runs_1e18 : ∃ c, steps (10 ^ 18) init = some c :=
  runs_of_go (R := 40) (by native_decide)

end H172963
