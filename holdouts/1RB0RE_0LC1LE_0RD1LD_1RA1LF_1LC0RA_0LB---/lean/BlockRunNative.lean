import BlockJump

/-!
# 218,230,194 phases of 1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---, compiled

598 jumps of BlockJump.lean from blank tape reach the start of phase 218,230,195 (py/blockiter.py), by compiled
evaluation (`native_decide`); run by check_big.sh, which loads the compiled modules.  Written by hand.
-/

namespace H53125

set_option exponentiation.threshold 1000000000

theorem run3_native : (run3 (tab 24) 598 y0).any (fun y => decide (10 ^ 38428430 ≤ y.z)) = true := by native_decide

/-- **No halt in the first 10^38428430 steps from blank tape** (the jumps are kernel-checked theorems, their
evaluation is compiled code). -/
theorem blank_blocks_native : ∃ s c, 10 ^ 38428430 ≤ s ∧ steps s init = some c := bound3 run3_native

end H53125
