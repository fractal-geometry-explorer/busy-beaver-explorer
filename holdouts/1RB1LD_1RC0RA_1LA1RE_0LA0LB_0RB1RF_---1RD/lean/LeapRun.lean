import Leaps

/-!
# 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD: no halt in the first `10^200,000` steps

The counter map followed from `X(2, 0, 3)` with rows of doublings at once (`Leaps.lean`), by `native_decide` with compiled code
(`check_leaps.sh`, 10 minutes).
-/

namespace H28830.Few

open TM

theorem no_halt_leaps : ∀ s, s ≤ 10 ^ 200000 → ∃ c, steps s init = some c :=
  far_sound (B := 664400) (f := 1000000000) (by native_decide)

end H28830.Few

#print axioms H28830.Few.no_halt_leaps
