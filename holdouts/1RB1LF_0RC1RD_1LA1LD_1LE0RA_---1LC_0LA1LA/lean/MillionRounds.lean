import Blocks

/-! # A million rounds, evaluated (`native_decide`)

No halt in the first 10^6 rounds, nor in the first 2^306,001 steps.  `BlocksLong.lean` (`check_big.sh`) goes to 10^9 rounds. -/

namespace H35366

open TM

theorem million : PairBlocks.far par start0 1000000 306000 = true := by native_decide

theorem million_rounds : (∀ i, i ≤ 1000000 → ∃ a c, orbit i = .ok a c) ∧
    ∃ m c, 2 ^ (306000 + 1) ≤ m ∧ steps m init = some c := far_steps million

end H35366
