import Cost

/-!
# 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD: no halt in the first 10^27 steps

`runC` follows the phase map for 8·10^9 phases from `PS 0 2` (reached from blank tape in 4 steps) and adds up the
step counts of the rounds; their total is at least 10^27 (`native_decide`, with compiled code: `check_long.sh`, about
25 minutes).  By `runs_of_reachesT` the machine runs that many steps without halting.
-/

namespace H149707

open TM

theorem no_halt_long : ∀ s, s ≤ 10 ^ 27 → ∃ c, steps s init = some c :=
  runs_of_reachesT (k := 8000000000) (by native_decide)

end H149707
