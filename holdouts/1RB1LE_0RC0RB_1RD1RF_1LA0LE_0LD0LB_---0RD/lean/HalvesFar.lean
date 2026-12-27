import Halves

/-!
# 1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD: no halt in the first 10^8,980 steps

121 rounds from step 3,154,988 on, followed by `half` (`Halves.lean`) and evaluated by `native_decide` with compiled code
loaded (`check_far.sh`).  The last round starts from a word of 823,269 cells.  The bound counts one step for each visit to
one place of the word.
-/

namespace H65208

open TM

set_option exponentiation.threshold 10000

/-- The rounds are done, and the largest number of repetitions has at least the size of 10^N + 1. -/
def farOK (n r N : Nat) : Bool :=
  match farBlank n r with
  | some M => decide (M ≠ 0 ∧ 10 ^ N + 1 ≤ 2 ^ M)
  | none => false

theorem farOK_sound (n₀ r N : Nat) (h : farOK n₀ r N = true) : ∃ n c, 10 ^ N ≤ n ∧ steps n init = some c := by
  unfold farOK at h
  split at h
  · next M hM =>
    obtain ⟨h0, h1⟩ := of_decide_eq_true h
    obtain ⟨n, c, hn, e⟩ := farBlank_sound n₀ r M h0 hM
    exact ⟨n, c, by omega, e⟩
  · cases h

theorem far_121 : farOK 3154988 121 8980 = true := by native_decide

/-- **1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD makes at least 10^8,980 steps from blank tape.** -/
theorem still_running : ∃ n c, 10 ^ 8980 ≤ n ∧ steps n init = some c := farOK_sound _ _ _ far_121

end H65208
