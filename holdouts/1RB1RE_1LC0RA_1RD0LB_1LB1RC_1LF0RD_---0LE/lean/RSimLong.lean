import RSimRun

/-!
# 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE: no halt in the first 10^317 steps

By the checked accelerated simulator of `TM/RSim.lean` (every move proved, every jump checked by running one period
symbolically), evaluated by `native_decide` with compiled code loaded: `check_big.sh`.  Written by
`holdouts/rsim_deep.py`.
-/

namespace H87254

open TM TM.RS

theorem rsim_long : ∃ c, TM.steps trans longN (TM.blankCfg .A) = some c :=
  run_ok trans .A longN 1000000000000000 (by native_decide : longN ≤ longRun)

end H87254
