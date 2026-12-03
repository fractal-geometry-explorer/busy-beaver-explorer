import RSimRun

/-!
# 1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF: no halt in the first 10^46000 steps

By the checked accelerated simulator of `TM/RSim.lean` (every move proved, every jump checked by running one period
symbolically), evaluated by `native_decide` with compiled code loaded: `check_big.sh`.  Written by
`holdouts/rsim_deep.py`.
-/

namespace H92948

open TM TM.RS

theorem rsim_long : ∃ c, TM.steps trans longN (TM.blankCfg .A) = some c :=
  run_ok trans .A longN 1000000000000000 (by native_decide : longN ≤ longRun)

end H92948
