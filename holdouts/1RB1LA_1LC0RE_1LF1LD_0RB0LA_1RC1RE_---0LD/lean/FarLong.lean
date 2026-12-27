import Far

/-!
# 1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD: a long run

About 1e+09 terms of the sequence with compiled code (`check_long.sh`, about 8 minutes): none stops the machine and
the last has more than 1000000000 binary digits.
-/

namespace H101957

open TM TM.DigitRun

theorem long : farRun 1000000000 1000000000 = true := by native_decide

/-- **No halt in the first `2^1000000000 - 4` steps.** -/
theorem no_halt_far_long : ∀ s, s ≤ 2 ^ 1000000000 - 4 → ∃ c, steps s init = some c := (run_of_far long).2

end H101957

#print axioms H101957.no_halt_far_long
