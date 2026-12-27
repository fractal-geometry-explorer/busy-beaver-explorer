import Blocks

/-!
# 36 rounds from blank tape: no halt in the first 10^18000 steps

After 76 steps from blank tape the machine is at the cut `0 0 V` with V the runs `1 3 6` (`start`, kernel).  Compiled
code then computes 36 rounds with `rounds` of `Blocks.lean` (a word of 675,374 cells at the end); by `rounds_sound`
the machine goes through all of them, and in the last one the left end sends the head on more than 10^18000 times.
`far_of` turns any such computation into a bound on the halting time; `RoundsFar.lean` uses it for 43 rounds.
-/

namespace H148028

open TM

/-- The first cut: V is `1 3 6`. -/
theorem start : steps 76 init = some (cut v₁) := by
  have h : fsteps 76 (FCfg.blank .A) = some ⟨[], false :: false :: v₁, .A⟩ := by decide +kernel
  exact blank_reaches trans h

/-- Do `K` rounds from the first cut take more than `T` steps? The two numbers in front bound the loops. -/
def roundsOK (K T : Nat) : Bool :=
  match rounds 1000000 1000000000 1000000000000 K ∅ v₁ 0 with
  | some (_, m) => decide (T ≤ m)
  | none => false

theorem far_of {K T : Nat} (h : roundsOK K T = true) : ∃ c, steps T init = some c := by
  unfold roundsOK at h
  split at h
  · rename_i v m e
    obtain ⟨n, h1, h2⟩ := rounds_sound K ∅ v₁ 0 v m e ⟨76, by omega, start⟩
    have h3 := of_decide_eq_true h
    rw [show n = T + (n - T) by omega] at h2
    exact steps_le trans h2
  · cases h

set_option exponentiation.threshold 20000 in
set_option maxHeartbeats 0 in
/-- **No halt in the first 10^18000 steps** (36 rounds; compiled evaluation). -/
theorem no_halt_far : ∃ c, steps (10 ^ 18000) init = some c :=
  far_of (K := 36) (by native_decide)

end H148028
