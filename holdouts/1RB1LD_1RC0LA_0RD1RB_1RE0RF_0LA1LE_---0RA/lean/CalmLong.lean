import CalmPair

/-!
# The three pairs run in step up to an event: no halt until then

Hand-written.  The faster engine for the stopped table (`CalmMachine.lean`) from blank tape in each of its three starts, by
`native_decide` (trusts Lean's compiler).  Each run is as long as it can be: the next rule stops, because the third
event of `StepPairs.lean` is on the tape.  Check it with compiled code loaded: `lean/check_long.sh`.
-/

namespace CalmLong

open TM Calm.Far

theorem runI : far 2174898 (2 ^ 241) .A = true := by native_decide

/-- **No halt of `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` in the first 10^72 steps from blank tape.** -/
theorem firstI (t : Nat) (h : t ≤ 10 ^ 72) : ∃ c, TM.steps StepPairs.PairI.transY t (blankCfg .A) = some c :=
  (CalmPair.pairI (long_of_far runI)).1 t (Nat.le_trans h (of_decide_eq_true (by decide +kernel)))

/-- **No halt of `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF` in the first 10^72 steps from blank tape.** -/
theorem secondI (t : Nat) (h : t ≤ 10 ^ 72) : ∃ c, TM.steps StepPairs.PairI.transX t (blankCfg .A) = some c := by
  refine (CalmPair.pairI (long_of_far runI)).2 t (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) _) ?_)
  exact of_decide_eq_true (by decide +kernel)

theorem runJ : far 74886931 (2 ^ 1400) .B = true := by native_decide

/-- **No halt of `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` in the first 10^421 steps from blank tape.** -/
theorem firstJ (t : Nat) (h : t ≤ 10 ^ 421) : ∃ c, TM.steps StepPairs.PairJ.transY t (blankCfg .A) = some c :=
  (CalmPair.pairJ (long_of_far runJ)).1 t (Nat.le_trans h (of_decide_eq_true (by decide +kernel)))

/-- **No halt of `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` in the first 10^420 steps from blank tape.** -/
theorem secondJ (t : Nat) (h : t ≤ 10 ^ 420) : ∃ c, TM.steps StepPairs.PairJ.transX t (blankCfg .A) = some c := by
  refine (CalmPair.pairJ (long_of_far runJ)).2 t (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) _) ?_)
  exact of_decide_eq_true (by decide +kernel)

theorem runK : far 13475309 (2 ^ 602) .D = true := by native_decide

/-- **No halt of `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` in the first 10^181 steps from blank tape.** -/
theorem firstK (t : Nat) (h : t ≤ 10 ^ 181) : ∃ c, TM.steps StepPairs.PairK.transY t (blankCfg .A) = some c :=
  (CalmPair.pairK (long_of_far runK)).1 t (Nat.le_trans h (of_decide_eq_true (by decide +kernel)))

/-- **No halt of `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF` in the first 10^180 steps from blank tape.** -/
theorem secondK (t : Nat) (h : t ≤ 10 ^ 180) : ∃ c, TM.steps StepPairs.PairK.transX t (blankCfg .A) = some c := by
  refine (CalmPair.pairK (long_of_far runK)).2 t (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) _) ?_)
  exact of_decide_eq_true (by decide +kernel)

end CalmLong

#print axioms CalmLong.firstI
#print axioms CalmLong.secondI
#print axioms CalmLong.firstJ
#print axioms CalmLong.secondJ
#print axioms CalmLong.firstK
#print axioms CalmLong.secondK
