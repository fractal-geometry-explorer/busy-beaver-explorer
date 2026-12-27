import SweepBound

/-!
# 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: no halt in the first 9.8·10^10 steps

300,000 sweeps of the proved sweep rule from `start` (step 18,219), with the step counts of `sweep_steps`, evaluated by
`native_decide` (about 3 minutes with `tools/lean/check_native.sh`; see `check_long.sh`).  The exact sum is
98,984,918,465.
-/

namespace H72026.Sweep

open TM

theorem boundOK_true : boundOK 300000 (98 * 10 ^ 9) = true := by native_decide

/-- No halt in the first 98,000,000,000 steps from blank tape. -/
theorem runs_bound : ∃ c, steps (98 * 10 ^ 9) init = some c := runs_of_boundOK boundOK_true

end H72026.Sweep

#print axioms H72026.Sweep.runs_bound
