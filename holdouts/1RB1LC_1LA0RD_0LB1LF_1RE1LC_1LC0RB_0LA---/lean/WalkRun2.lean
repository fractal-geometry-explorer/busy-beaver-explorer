import Walk

/-!
# 1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---: no halt in the first `10^100,000,000` steps

10,000 moves of `NestFast.lean` one by one, then many stages at once (`Walk.lean`), with 45 words in a table.  Evaluated by `native_decide` with
compiled code (`check_walk.sh`, 5 minutes); not part of `check.sh`.
-/

namespace H65944

open TM

theorem no_halt_walk2 : ∀ t, t ≤ 10 ^ 100000000 → ∃ c, TM.steps sis2 t (blankCfg .A) = some c :=
  sister2_walk (K := 10000) (N := 45) (gap := 110) (f := 4000) (B := 332200000) (by native_decide)

end H65944

#print axioms H65944.no_halt_walk2
