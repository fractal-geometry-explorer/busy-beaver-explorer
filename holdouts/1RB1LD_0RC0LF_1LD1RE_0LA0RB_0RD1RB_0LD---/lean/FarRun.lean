import Far

/-!
# 1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---: no halt in the first 10^6,020 steps

40,000 rounds from blank tape, evaluated by `native_decide` with compiled code loaded (`check_far.sh`).  In the last rounds
the head visits places of the word 2^19,999 times, and each visit takes a step.
-/

namespace H173741

open TM

set_option exponentiation.threshold 20000

theorem far_40000 : farOK 40000 19999 = true := by native_decide

/-- **The machine makes at least 10^6,020 steps from blank tape.** -/
theorem still_running : ∃ n c, 10 ^ 6020 ≤ n ∧ steps n init = some c := by
  obtain ⟨n, c, hn, e⟩ := far_sound far_40000
  exact ⟨n, c, Nat.le_trans (by decide +kernel) hn, e⟩

end H173741
