import ParityRun

/-!
# 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---: 10^18 steps without a halt

The run of `ParityRun.lean`, taken further.  Checked by `check_far.sh` with compiled code, not by `check.sh`.
-/

namespace H139962

/-- **10^18 steps from blank tape without a halt**, by compiled evaluation (`native_decide`). -/
theorem blank_runs_1e18 : ∃ c, steps (10 ^ 18) init = some c :=
  runs_of_go (D := 26) (by native_decide)

end H139962
