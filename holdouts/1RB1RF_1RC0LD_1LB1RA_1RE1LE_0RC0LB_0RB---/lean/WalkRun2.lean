import Walk

/-!
# 1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---: no halt in the first `10^100,000,000` steps

12,002 moves of `NestFast.lean` one by one, then many stages at once (`Walk.lean`), with the first 81 rungs in a table.  Evaluated by
`native_decide` with compiled code (`check_walk.sh`, 13 minutes); not part of `check.sh`.
-/

namespace H65352

open TM

theorem sister2_no_halt_walk : ∀ t, t ≤ 10 ^ 100000000 → ∃ c, TM.steps sis2 t (blankCfg .A) = some c :=
  sister2_walk (K := 12002) (N := 80) (gap := 62) (f := 4000) (B := 332200000) (by native_decide)

end H65352

#print axioms H65352.sister2_no_halt_walk
