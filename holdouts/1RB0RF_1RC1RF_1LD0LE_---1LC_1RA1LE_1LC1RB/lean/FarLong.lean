import Far

/-!
# 1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB: a long run

About 2.4e+09 terms of the sequence with compiled code (`check_long.sh`, about 18 minutes): none stops the machine and
the last has more than 1000000000 binary digits.
-/

namespace H144815

open TM TM.DigitRun

theorem long : farRun 2400000000 1000000000 = true := by native_decide

/-- **No halt in the first `2^1000000000 - 4` steps.** -/
theorem no_halt_far_long : ∀ s, s ≤ 2 ^ 1000000000 - 4 → ∃ c, steps s init = some c := (run_of_far long).2

end H144815

#print axioms H144815.no_halt_far_long
