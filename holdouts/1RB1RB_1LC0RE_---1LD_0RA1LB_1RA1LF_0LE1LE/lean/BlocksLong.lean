import Blocks

/-! # A billion rounds of the plain map, evaluated with compiled code (`native_decide`, `check_big.sh`)

No halt in the first 5·10^8 rounds of the machine, nor in the first 2^306,000,001 > 10^92,000,000 steps. -/

namespace H159080

open TM

theorem billion : PairBlocks.far par start0 (2 * 500000000) 306000000 = true := by native_decide

theorem billion_rounds : (∀ i, i ≤ 500000000 → orb i ≠ none) ∧
    ∃ m c, 2 ^ (306000000 + 1) ≤ m ∧ steps m init = some c := far_steps billion

#print axioms billion_rounds

end H159080
