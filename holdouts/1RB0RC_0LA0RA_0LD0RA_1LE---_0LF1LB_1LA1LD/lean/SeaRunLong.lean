import SeaRun

/-!
# 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD: 10^18 steps without a halt

The run of `SeaRun.lean`, taken further.  It takes a while, so `check.sh` leaves it out; `check.sh long` checks it too.
-/

namespace H87199

/-- **10^18 steps from blank tape without a halt**, by compiled evaluation (`native_decide`). -/
theorem blank_runs_1e18 : ∃ c, steps (10 ^ 18) init = some c :=
  runs_of_go (R := 40) (by native_decide)

end H87199
