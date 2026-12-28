import Walk

/-!
# 1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---: no halt in the first `10^100,000,000` steps

2,000 steps of the model one by one, then many steps at once (`Walk.lean`).  Evaluated by `native_decide` with compiled code
(`check_walk.sh`, 6 minutes); not part of `check.sh`.
-/

namespace H126070

theorem no_halt_walk : ∀ t, t ≤ 10 ^ 100000000 → ∃ c, TM.steps H126070.trans t (TM.blankCfg .A) = some c :=
  H126070.walk (K := 2000) (gap := 62) (f := 4000) (B := 332200000) (by native_decide)

end H126070

#print axioms H126070.no_halt_walk
