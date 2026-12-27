import Fast

/-!
# No halt in the first 10^100000 steps

One evaluation of the fast run by `native_decide`, with 8 · 10^8 rules and jumps.  Run it with `check_big.sh`, which
loads compiled code (34 minutes).
-/

namespace H39050.Fast

open TM

theorem runs_long : ∃ c, steps (10 ^ 100000) init = some c :=
  runs_of_fast (f := 800000000) (by native_decide)

end H39050.Fast
