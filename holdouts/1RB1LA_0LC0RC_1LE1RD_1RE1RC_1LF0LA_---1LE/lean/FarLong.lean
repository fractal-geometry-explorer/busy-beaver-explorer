import Far

/-!
# 1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE: a long run

About 2.4e+09 terms of the sequence with compiled code (`check_long.sh`, about 17 minutes): none stops the machine and
the last has more than 1000000000 binary digits.
-/

namespace H31371

open TM TM.DigitRun

theorem long : farRun 2400000000 1000000000 = true := by native_decide

/-- **No halt in the first `2^1000000000 - 4` steps.** -/
theorem no_halt_far_long : ∀ s, s ≤ 2 ^ 1000000000 - 4 → ∃ c, steps s init = some c := (run_of_far long).2

end H31371

#print axioms H31371.no_halt_far_long
