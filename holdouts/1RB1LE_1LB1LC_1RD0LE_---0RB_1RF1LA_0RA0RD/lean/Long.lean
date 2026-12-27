import Width

/-!
# 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD: no halt in the first 10^320000 steps

`itr` applies `J` (DeepMind's map with sweeps and odd runs jumped) 1.2·10^7 times from `start` (step 12) and reaches a
hub state whose last 1 is more than 10^320000 cells right of the head (`native_decide`, with compiled code:
`check_long.sh`, about 20 minutes).  A 1 that far out takes that many steps to write, so by `runs_of_reachW` the
machine runs that many steps without halting.
-/

namespace H25239

open TM

theorem no_halt_long : ∀ s, s ≤ 10 ^ 320000 → ∃ c, steps s init = some c :=
  runs_of_reachW (k := 12000000) (by native_decide)

end H25239
