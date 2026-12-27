import Blocks

/-! # A billion rounds, evaluated with compiled code (`native_decide`, `check_big.sh`)

No halt in the first 10^9 rounds, nor in the first 2^306,000,001 > 10^92,000,000 steps. -/

namespace H151747

open TM

theorem billion : far 1000000000 306000000 = true := by native_decide

theorem billion_rounds : (∀ i, i ≤ 1000000000 → orbit i ≠ none) ∧
    ∃ m c, 2 ^ (306000000 + 1) ≤ m ∧ steps m init = some c := far_sound billion

#print axioms billion_rounds

end H151747
