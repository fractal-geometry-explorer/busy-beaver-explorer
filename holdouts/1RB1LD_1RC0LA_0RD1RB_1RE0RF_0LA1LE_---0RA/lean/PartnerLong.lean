import Partner

/-!
# Three machines with table W: long runs past the events

Hand-written.  The engine of `Partner.lean` from its three starts, by `native_decide` (trusts Lean's compiler).  Check it
with compiled code loaded: `lean/check_long.sh`.
-/

namespace PartnerLong

open TM Partner

theorem shorter {p : H164391.St} {N t : Nat} (h : ∃ c, steps StepPairs.transW N (blankCfg p) = some c) (ht : t ≤ N) :
    ∃ c, steps StepPairs.transW t (blankCfg p) = some c := by
  obtain ⟨c, hc⟩ := h
  rw [show N = t + (N - t) by omega] at hc
  exact steps_le _ hc

theorem runI : far 150000000 (2 ^ 1999) startI = true := by native_decide

/-- **No halt of `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF` in the first 10^601 steps from blank tape.** -/
theorem longI (t : Nat) (h : t ≤ 10 ^ 601) : ∃ c, TM.steps StepPairs.PairI.transX t (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := shorter (long_of_far followsI runI) (Nat.le_trans h (of_decide_eq_true (by decide +kernel)))
  exact ⟨_, CalmPair.steps_rename StepPairs.PairI.renX t hc⟩

theorem runJ : far 500000000 (2 ^ 3662) startJ = true := by native_decide

/-- **No halt of `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` in the first 10^1102 steps from blank tape.** -/
theorem longJ (t : Nat) (h : t ≤ 10 ^ 1102) : ∃ c, TM.steps StepPairs.PairJ.transX t (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := shorter (long_of_far followsJ runJ) (Nat.le_trans h (of_decide_eq_true (by decide +kernel)))
  exact ⟨_, CalmPair.steps_rename StepPairs.PairJ.renX t hc⟩

theorem runK : far 150000000 (2 ^ 2064) startK = true := by native_decide

/-- **No halt of `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF` in the first 10^621 steps from blank tape.** -/
theorem longK (t : Nat) (h : t ≤ 10 ^ 621) : ∃ c, TM.steps StepPairs.PairK.transX t (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := shorter (long_of_far followsK runK) (Nat.le_trans h (of_decide_eq_true (by decide +kernel)))
  exact ⟨_, CalmPair.steps_rename StepPairs.PairK.renX t hc⟩

end PartnerLong

#print axioms PartnerLong.longI
#print axioms PartnerLong.longJ
#print axioms PartnerLong.longK
