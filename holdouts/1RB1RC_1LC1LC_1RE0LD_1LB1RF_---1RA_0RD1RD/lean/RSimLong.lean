import RSimRun

/-!
# 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD: no halt in the first 10^43100 steps

By the checked accelerated simulator of `TM/RSim.lean` (every move proved, every jump checked by running one period
symbolically), evaluated by `native_decide` with compiled code loaded: `check_big.sh`.  Written by
`holdouts/rsim_deep.py`.
-/

namespace H151747

open TM TM.RS

theorem rsim_long : ∃ c, TM.steps trans longN (TM.blankCfg .A) = some c :=
  run_ok trans .A longN 1000000000000000 (by native_decide : longN ≤ longRun)

end H151747
