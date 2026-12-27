import Cost

/-!
# 1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE: no halt in the first 10^28 steps

`runC` follows the node map for 6·10^9 nodes from `Tv none 2 0` (blank tape after 7 steps) and adds up the step
counts of the rounds; their total is at least 10^28 (`native_decide`, with compiled code: `check_long.sh`, about 50
minutes).  By `runs_of_reachesT` the machine runs that many steps without halting.
-/

namespace H21883

open TM

theorem no_halt_long : ∀ s, s ≤ 10 ^ 28 → ∃ c, steps s init = some c :=
  runs_of_reachesT (k := 6000000000) (by native_decide)

end H21883
