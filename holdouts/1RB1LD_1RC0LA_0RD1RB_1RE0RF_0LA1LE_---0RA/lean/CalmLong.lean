import CalmPair

/-!
# No halt in the first 10^185 and 10^184 steps

Hand-written.  The run of `CalmRun.lean` taken much further, 6,000,000 moves of the engine for the stopped table, by
`native_decide` (trusts Lean's compiler).  Check it with compiled code loaded: `lean/check_long.sh`.
-/

namespace CalmLong

open TM CalmPair

theorem far_run : far 6000000 (2 ^ 616) nodeB = true := by native_decide

/-- **No halt of `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` in the first 10^185 steps from blank tape.** -/
theorem first_lasts (t : Nat) (h : t ≤ 10 ^ 185) : ∃ c, TM.steps StepPairs.PairJ.transY t (blankCfg .A) = some c :=
  (pair_lasts (long_of_far cfg_nodeB far_run)).1 t (Nat.le_trans h (of_decide_eq_true (by decide +kernel)))

/-- **No halt of `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` in the first 10^184 steps from blank tape.** -/
theorem second_lasts (t : Nat) (h : t ≤ 10 ^ 184) : ∃ c, TM.steps StepPairs.PairJ.transX t (blankCfg .A) = some c := by
  refine (pair_lasts (long_of_far cfg_nodeB far_run)).2 t (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 33) ?_)
  exact of_decide_eq_true (by decide +kernel)

end CalmLong

#print axioms CalmLong.first_lasts
#print axioms CalmLong.second_lasts
