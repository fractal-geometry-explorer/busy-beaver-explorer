import Walk

/-!
# 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---: no halt in the first `10^100,000,000` steps

10,005 moves of `NestFast.lean` one by one, then many stages at once (`Walk.lean`), with 45 words in a table.  Evaluated by `native_decide` with
compiled code (`check_walk.sh`, 5 minutes); not part of `check.sh`.
-/

namespace H65944

open TM

theorem no_halt_walk : ∀ t, t ≤ 10 ^ 100000000 → ∃ c, steps t init = some c :=
  lead_walk (K := 10005) (N := 45) (gap := 110) (f := 4000) (B := 332200000) (by native_decide)

end H65944

#print axioms H65944.no_halt_walk
