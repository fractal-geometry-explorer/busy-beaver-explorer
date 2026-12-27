import Cost

/-!
# 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC: no halt in the first 10^28 steps

`runC` follows the visit map for 6·10^9 visits from `S(0, 4, 1)` (blank tape after 43 steps) and adds up the step
counts of the rounds; their total is at least 10^28 (`native_decide`, with compiled code: `check_long.sh`, about 35
minutes).  By `runs_of_reachesT` the machine runs that many steps without halting.
-/

namespace H50923

open TM

theorem no_halt_long : ∀ s, s ≤ 10 ^ 28 → ∃ c, steps s init = some c :=
  runs_of_reachesT (k := 6000000000) (by native_decide)

end H50923
