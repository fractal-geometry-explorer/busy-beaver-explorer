import ParityRun

/-!
# 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---: 10^18 steps without a halt

The run of `ParityRun.lean`, taken further.  Checked by `check_far.sh` with compiled code, not by `check.sh`.
-/

namespace H76942

/-- **10^18 steps from blank tape without a halt**, by compiled evaluation (`native_decide`). -/
theorem blank_runs_1e18 : ∃ c, steps (10 ^ 18) init = some c :=
  runs_of_go (D := 26) (by native_decide)

end H76942
