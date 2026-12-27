import PartnerE

/-!
# `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF`: a long run

The engine of `Partner.lean` from the start in `PartnerE.lean`, by `native_decide` (trusts Lean's compiler).  Check it with
compiled code loaded: `lean/check_long.sh PartnerELong.lean`.
-/

namespace PartnerELong

open TM Partner PartnerE

theorem runE : far 450000000 (2 ^ 3622) startE = true := by native_decide

/-- **No halt of `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF` in the first 10^1090 steps from blank tape.** -/
theorem longE (t : Nat) (h : t ≤ 10 ^ 1090) : ∃ c, TM.steps transX t (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := long (long_of_far followsE runE)
  have ht : t ≤ 2 ^ 3622 := Nat.le_trans h (of_decide_eq_true (by decide +kernel))
  rw [show 2 ^ 3622 = t + (2 ^ 3622 - t) from (Nat.add_sub_cancel' ht).symm] at hc
  exact steps_le _ hc

end PartnerELong

#print axioms PartnerELong.longE
