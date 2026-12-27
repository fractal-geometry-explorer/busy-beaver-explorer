import Width

/-!
# 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: no halt in the first 10^330000 steps

`itr` applies the phase map 2.5·10^7 times from `A [7]` (step 120) and reaches a round start whose last 1 is more than
10^330000 cells right of the head (`native_decide`, with compiled code: `check_long.sh`, about 15 minutes).  A 1 that
far out takes that many steps to write, so by `runs_of_reachW` the machine runs that many steps without halting.
-/

namespace H4905

open TM

theorem no_halt_long : ∀ s, s ≤ 10 ^ 330000 → ∃ c, steps s init = some c :=
  runs_of_reachW (k := 25000000) (by native_decide)

end H4905
