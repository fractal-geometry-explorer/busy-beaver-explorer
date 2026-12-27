import Cost

/-!
# 1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---: no halt in the first 1.3·10^27 steps

`go` makes 4·10^9 moves of DeepMind's map from blank tape (a whole run of sweeps, or one other clause) and adds up
their exact step counts (`Cost.lean`); the total, 1.33·10^27, is at least 1.3·10^27 (`native_decide`, with compiled
code: `check_long.sh`).  By `runs_of_go` the machine runs that many steps without halting.
-/

namespace H9516

open TM

theorem no_halt_long : ∃ d, steps (13 * 10 ^ 26) init = some d :=
  runs_of_go (fuel := 4000000000) (by native_decide)

end H9516
