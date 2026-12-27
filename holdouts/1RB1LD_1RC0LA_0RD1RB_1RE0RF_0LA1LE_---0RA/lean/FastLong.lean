import Far
import CalmPair

/-!
# Three machines with one table: long runs past the events

Hand-written.  The faster engine (`Fast.lean`) from blank tape in states A, B and D of the table of `Machine.lean`, by
`native_decide` (trusts Lean's compiler).  Check it with compiled code loaded: `lean/check_long.sh`.
-/

namespace FastLong

open TM H164391.Far

theorem runI : far 150000000 (2 ^ 1955) .A = true := by native_decide

/-- **No halt of `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` in the first 10^588 steps from blank tape.** -/
theorem longI (t : Nat) (h : t ≤ 10 ^ 588) : ∃ c, TM.steps StepPairs.PairI.transY t (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := long_of_far runI
  have e : 2 ^ 1955 = t + (2 ^ 1955 - t) :=
    (Nat.add_sub_of_le (Nat.le_trans h (of_decide_eq_true (by decide +kernel)))).symm
  rw [e] at hc
  obtain ⟨d, hd⟩ := steps_le _ hc
  exact ⟨_, CalmPair.steps_rename StepPairs.PairI.renY t hd⟩

theorem runJ : far 500000000 (2 ^ 3760) .B = true := by native_decide

/-- **No halt of `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` in the first 10^1131 steps from blank tape.** -/
theorem longJ (t : Nat) (h : t ≤ 10 ^ 1131) : ∃ c, TM.steps StepPairs.PairJ.transY t (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := long_of_far runJ
  have e : 2 ^ 3760 = t + (2 ^ 3760 - t) :=
    (Nat.add_sub_of_le (Nat.le_trans h (of_decide_eq_true (by decide +kernel)))).symm
  rw [e] at hc
  obtain ⟨d, hd⟩ := steps_le _ hc
  exact ⟨_, CalmPair.steps_rename StepPairs.PairJ.renY t hd⟩

theorem runK : far 150000000 (2 ^ 2150) .D = true := by native_decide

/-- **No halt of `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` in the first 10^647 steps from blank tape.** -/
theorem longK (t : Nat) (h : t ≤ 10 ^ 647) : ∃ c, TM.steps StepPairs.PairK.transY t (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := long_of_far runK
  have e : 2 ^ 2150 = t + (2 ^ 2150 - t) :=
    (Nat.add_sub_of_le (Nat.le_trans h (of_decide_eq_true (by decide +kernel)))).symm
  rw [e] at hc
  obtain ⟨d, hd⟩ := steps_le _ hc
  exact ⟨_, CalmPair.steps_rename StepPairs.PairK.renY t hd⟩

end FastLong

#print axioms FastLong.longI
#print axioms FastLong.longJ
#print axioms FastLong.longK
