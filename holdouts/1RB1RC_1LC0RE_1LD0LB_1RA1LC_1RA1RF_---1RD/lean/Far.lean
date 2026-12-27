import Epoch

/-!
# No halt in the first 10^(5.6 * 10^34) steps

`plan` (`Epoch.lean`) carries the run through the third event, at about 2.4 * 10^73 steps, and finds more than 4.67 * 10^35 counters mod 4
in front of the new junk.  The first counter is asked about `(4/3)^M` times before a second question gets through `M` counters.
-/

namespace H136824

/-- Compiled evaluation, two minutes. -/
theorem plan_checks : plan 0 (25 * 18666666666666666666666666666666667) = true := by native_decide

theorem no_halt_until (e : Nat) (he : e ≤ 56 * 10 ^ 33) : ∃ c, steps (10 ^ e) init = some c := by
  obtain ⟨M, t, c, hM, h, hs⟩ := plan_sound plan_checks
  have h1 : 10 ^ e < t + 1 := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_of_le_of_lt he (by decide))) (ten hM h)
  rw [show t = 10 ^ e + (t - 10 ^ e) by omega] at hs
  exact TM.steps_le trans hs

/-- **No halt in the first `10^(56 * 10^33)` steps.** -/
theorem no_halt_far_far : ∃ c, steps (10 ^ (56 * 10 ^ 33)) init = some c := no_halt_until _ (Nat.le_refl _)

#print axioms no_halt_far_far

end H136824
