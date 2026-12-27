import Blocks

/-! # A million rounds of the plain map, evaluated (`native_decide`)

No halt in the first 500,000 rounds of the machine, nor in the first 2^306,001 steps.  `BlocksLong.lean` (`check_big.sh`)
goes to 10^9 rounds of the plain map. -/

namespace H159080

open TM

theorem million : PairBlocks.far par start0 (2 * 500000) 306000 = true := by native_decide

theorem million_rounds : (∀ i, i ≤ 500000 → orb i ≠ none) ∧
    ∃ m c, 2 ^ (306000 + 1) ≤ m ∧ steps m init = some c := far_steps million

end H159080
