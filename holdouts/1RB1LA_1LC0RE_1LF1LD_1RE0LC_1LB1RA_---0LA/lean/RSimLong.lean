import RSimRun

/-!
# 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA: no halt in the first 10^108000 steps

By the checked accelerated simulator of `TM/RSim.lean` (every move proved, every jump checked by running one period
symbolically), evaluated by `native_decide` with compiled code loaded: `check_big.sh`.  Written by
`holdouts/rsim_deep.py`.
-/

namespace H130861

open TM TM.RS

theorem rsim_long : ∃ c, TM.steps trans longN (TM.blankCfg .A) = some c :=
  run_ok trans .A longN 1000000000000000 (by native_decide : longN ≤ longRun)

end H130861
