import Cost

/-!
# 1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA: no halt in the first 2·10^26 steps

`runC` applies `G` 9·10^9 times from `s [] 3 []` (blank tape after 8 steps) and adds up the lower bounds for the
rounds; their total is at least 2·10^26 (`native_decide`, with compiled code: `check_long.sh`, about 25 minutes).
By `runs_of_reachesT` the machine runs that many steps without halting.
-/

namespace H139325

open TM

theorem no_halt_long : ∀ s, s ≤ 2 * 10 ^ 26 → ∃ c, steps s init = some c :=
  runs_of_reachesT (k := 9000000000) (by native_decide)

end H139325
