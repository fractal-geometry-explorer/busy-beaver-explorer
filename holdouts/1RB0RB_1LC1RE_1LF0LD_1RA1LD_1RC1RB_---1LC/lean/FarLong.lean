import Far

/-!
# 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC: a long run

About 2.4e+09 terms of the sequence with compiled code (`check_long.sh`, about 17 minutes): none stops the machine and
the last has more than 1000000000 binary digits.
-/

namespace H53489

open TM TM.DigitRun

theorem long : farRun 2400000000 1000000000 = true := by native_decide

/-- **No halt in the first `2^1000000000 - 4` steps.** -/
theorem no_halt_far_long : ∀ s, s ≤ 2 ^ 1000000000 - 4 → ∃ c, steps s init = some c := (run_of_far long).2

end H53489

#print axioms H53489.no_halt_far_long
