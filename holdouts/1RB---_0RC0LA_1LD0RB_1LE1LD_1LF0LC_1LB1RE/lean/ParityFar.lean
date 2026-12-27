import ParityRun

/-!
# 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE: 10^18 steps without a halt

The run of `ParityRun.lean`, taken further.  Checked by `check_far.sh` with compiled code, not by `check.sh`.
-/

namespace H24506

/-- **10^18 steps from blank tape without a halt**, by compiled evaluation (`native_decide`). -/
theorem blank_runs_1e18 : ∃ c, steps (10 ^ 18) init = some c :=
  runs_of_go (D := 26) (by native_decide)

end H24506
