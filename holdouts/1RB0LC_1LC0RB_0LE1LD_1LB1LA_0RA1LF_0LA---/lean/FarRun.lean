import Far

/-!
# 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---: no halt in the first 10^300 steps

Evaluated by `native_decide` with compiled code loaded (`check_far.sh`).
-/

namespace H74449

open TM

theorem far_1000 : far 1000 = true := by native_decide

/-- **The machine makes at least 10^300 steps from blank tape.** -/
theorem still_running : ∃ n c, 10 ^ 300 ≤ n ∧ steps n init = some c := by
  obtain ⟨n, c, hn, e⟩ := far_sound far_1000
  have : 10 ^ 300 + 1 ≤ 2 ^ 1000 := by decide +kernel
  exact ⟨n, c, by omega, e⟩

end H74449
