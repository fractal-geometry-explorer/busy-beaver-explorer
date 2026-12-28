import Walk

/-!
# 1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---: no halt in the first `10^100,000,000` steps

2,000 steps of the model one by one, then many steps at once (`Walk.lean`).  Evaluated by `native_decide` with compiled code
(`check_walk.sh`, 6 minutes); not part of `check.sh`.
-/

namespace H22465

theorem no_halt_walk : ∀ t, t ≤ 10 ^ 100000000 → ∃ c, TM.steps H22465.trans t (TM.blankCfg .A) = some c :=
  H22465.walk (K := 2000) (gap := 62) (f := 4000) (B := 332200000) (by native_decide)

end H22465

#print axioms H22465.no_halt_walk
