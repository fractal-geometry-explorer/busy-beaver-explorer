import GroupBound

/-!
# 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: no halt in the first 10^17 steps

60,100,000 rounds of the groups, with the step counts of `runs_of_boundF`, evaluated by `native_decide`
(see `check_far.sh`).
-/

namespace H72026.Sweep

open TM

theorem boundF_true : boundF 60100000 (10 ^ 17) = true := by native_decide

/-- No halt in the first 100,000,000,000,000,000 steps from blank tape. -/
theorem runs_far : ∃ c, steps (10 ^ 17) init = some c := runs_of_boundF boundF_true

end H72026.Sweep

#print axioms H72026.Sweep.runs_far
