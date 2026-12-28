import Walk

/-!
# 1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---: no halt in the first `10^100,000,000` steps

12,000 moves of `NestFast.lean` one by one, then many stages at once (`Walk.lean`), with the first 81 rungs in a table.  Evaluated by
`native_decide` with compiled code (`check_walk.sh`, 13 minutes); not part of `check.sh`.
-/

namespace H65352

open TM

theorem sister1_no_halt_walk : ∀ t, t ≤ 10 ^ 100000000 → ∃ c, TM.steps sis1 t (blankCfg .A) = some c :=
  sister1_walk (K := 12000) (N := 80) (gap := 62) (f := 4000) (B := 332200000) (by native_decide)

end H65352

#print axioms H65352.sister1_no_halt_walk
