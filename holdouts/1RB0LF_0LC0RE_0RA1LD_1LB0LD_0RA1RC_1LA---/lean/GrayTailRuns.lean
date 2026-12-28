import GrayTail

/-!
# No halt in the first 10^1400 steps, for this machine and for its twin

4,000 phases of each run, by compiled code (`native_decide`) with the checker of `GrayTail.lean`.  Not in `check.sh`:
run `./check.sh` once, then `./check_native.sh GrayTailRuns.lean` (about 22 minutes).
-/

namespace H129771.Gray

open TM H129771

/-- **This machine makes 10^1400 steps from blank tape without a halt.** -/
theorem no_halt_far_own : ∃ d, steps (10 ^ 1400) init = some d := far_own 3999 (by native_decide)

/-- **The twin 1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD--- makes 10^1400 steps from blank tape without a halt.** -/
theorem no_halt_far_twin : ∃ d, TM.steps H29537.trans (10 ^ 1400) (blankCfg H29537.St.A) = some d :=
  far_twin' 3999 (by native_decide)

#print axioms no_halt_far_own
#print axioms no_halt_far_twin

end H129771.Gray
