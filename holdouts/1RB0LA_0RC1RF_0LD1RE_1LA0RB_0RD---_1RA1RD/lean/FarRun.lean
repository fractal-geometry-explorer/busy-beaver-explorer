import Far

/-!
# 1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD: no halt in the first 10^451 steps

Evaluated by `native_decide` with compiled code loaded (`check_far.sh`).
-/

namespace H21606

open TM

theorem far_1500 : far 1500 = true := by native_decide

/-- **The machine makes at least 10^451 steps from blank tape.** -/
theorem still_running : ∃ n c, 10 ^ 451 ≤ n ∧ steps n init = some c := by
  obtain ⟨n, c, hn, e⟩ := far_sound far_1500
  have : 10 ^ 451 + 1 ≤ 2 ^ 1500 := by decide +kernel
  exact ⟨n, c, by omega, e⟩

end H21606
