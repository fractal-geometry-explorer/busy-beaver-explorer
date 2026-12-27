import Twin

/-!
# The twin 1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC: no halt in the first 10^20000 steps

One evaluation of the fast run by `native_decide`, with 2 · 10^8 rules and jumps.  Run it with `check_twin.sh`, which
loads compiled code.
-/

namespace H39050.Twin

open TM

theorem runs_long : ∃ c, TM.steps trans' (10 ^ 20000) (blankCfg .A) = some c :=
  runs_of_fast (f := 200000000) (by native_decide)

end H39050.Twin
