import ParityRun

/-!
# 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---: 10^18 steps without a halt

The run of `ParityRun.lean`, taken further.  Checked by `check_far.sh` with compiled code, not by `check.sh`.
-/

namespace H48565

/-- **10^18 steps from blank tape without a halt**, by compiled evaluation (`native_decide`). -/
theorem blank_runs_1e18 : ∃ c, steps (10 ^ 18) init = some c :=
  runs_of_go (D := 26) (by native_decide)

end H48565
