import ClosedRun

/-!
# 1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA: no halt in the first 10^585,000 steps

2,500,000 resets of the closed map `G` (`ClosedMap.lean`) from the block `1^44`, evaluated by `native_decide` with
compiled code loaded (`check_long.sh`).  The block then has more than 2^972,350 ones.
-/

namespace H165234

/-- The first 2,500,000 resets do not halt, and the next one is still running at step `10^585,000`. -/
theorem closed_long : (∃ t, iterG 2500000 44 = some t) ∧ ∃ c, steps farN init = some c :=
  no_halt_of_run (by native_decide : farOK = true)

end H165234
