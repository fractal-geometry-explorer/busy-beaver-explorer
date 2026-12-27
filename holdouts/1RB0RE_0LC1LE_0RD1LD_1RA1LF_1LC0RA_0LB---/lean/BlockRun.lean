import BlockJump

/-!
# 598,125 phases of 1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---, in the kernel

338 jumps of BlockJump.lean from blank tape reach the start of phase 598,126 (py/blockiter.py), with exact integers in
Lean's kernel, in about half a minute.  Written by hand.
-/

namespace H53125

set_option exponentiation.threshold 1000000000

theorem run3_kernel : (run3 (tab 16) 338 y0).any (fun y => decide (10 ^ 105325 ≤ y.z)) = true := by decide +kernel

/-- **No halt in the first 10^105325 steps from blank tape** (kernel). -/
theorem blank_blocks_kernel : ∃ s c, 10 ^ 105325 ≤ s ∧ steps s init = some c := bound3 run3_kernel

end H53125
