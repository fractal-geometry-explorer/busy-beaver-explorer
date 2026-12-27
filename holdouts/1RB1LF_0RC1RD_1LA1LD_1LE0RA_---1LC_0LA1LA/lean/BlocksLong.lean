import Blocks

/-! # A billion rounds, evaluated with compiled code (`native_decide`, `check_big.sh`)

No halt in the first 10^9 rounds, nor in the first 2^306,000,001 > 10^92,000,000 steps. -/

namespace H35366

open TM

theorem billion : PairBlocks.far par start0 1000000000 306000000 = true := by native_decide

theorem billion_rounds : (∀ i, i ≤ 1000000000 → ∃ a c, orbit i = .ok a c) ∧
    ∃ m c, 2 ^ (306000000 + 1) ≤ m ∧ steps m init = some c := far_steps billion

#print axioms billion_rounds

end H35366
