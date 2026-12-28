import Walk

/-!
# 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---: no halt in the first `10^100,000,000` steps

12,012 moves of `NestFast.lean` one by one, then many stages at once (`Walk.lean`), with the first 81 rungs in a table.  Evaluated by
`native_decide` with compiled code (`check_walk.sh`, 13 minutes); not part of `check.sh`.
-/

namespace H65352

open TM

theorem no_halt_walk : ∀ t, t ≤ 10 ^ 100000000 → ∃ c, steps t init = some c :=
  lead_walk (K := 12012) (N := 80) (gap := 62) (f := 4000) (B := 332200000) (by native_decide)

end H65352

#print axioms H65352.no_halt_walk
