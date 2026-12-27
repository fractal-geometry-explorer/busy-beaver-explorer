import Far

/-!
# 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB: a long run

About 9.9e+08 terms of the sequence with compiled code (`check_long.sh`, about 15 minutes): none stops the machine and
the last has more than 330000000 binary digits.
-/

namespace H86694

open TM TM.DigitRun

theorem long : farRun 990000000 330000000 = true := by native_decide

/-- **No halt in the first `2^330000000 - 4` steps.** -/
theorem no_halt_far_long : ∀ s, s ≤ 2 ^ 330000000 - 4 → ∃ c, steps s init = some c := (run_of_far long).2

end H86694

#print axioms H86694.no_halt_far_long
