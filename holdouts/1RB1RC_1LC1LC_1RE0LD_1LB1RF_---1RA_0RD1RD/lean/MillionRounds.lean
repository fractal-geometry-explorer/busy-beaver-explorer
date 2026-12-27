import Blocks

/-! # A million rounds, evaluated (`native_decide`): no halt in the first 10^6 rounds, nor in the first 2^306,001 steps

`BlocksLong.lean` (checked by `check_big.sh`) does the same for 10^9 rounds. -/

namespace H151747

open TM

theorem million : far 1000000 306000 = true := by native_decide

theorem million_rounds : (∀ i, i ≤ 1000000 → orbit i ≠ none) ∧
    ∃ m c, 2 ^ (306000 + 1) ≤ m ∧ steps m init = some c := far_sound million

end H151747
