import Cost

/-!
# 1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC: no halt in the first 5·10^26 steps

`runC` applies `J` (the halving map, all rounds of one block at once) 8·10^9 times from `hv [] 0 0 [1]` (blank tape
after 10 steps) and adds up the step counts; their total is at least 5·10^26 (`native_decide`, with compiled code:
`check_long.sh`, about 28 minutes).  By `runs_of_reachesT` the machine runs that many steps without halting.
-/

namespace H40644

open TM

namespace Halving

theorem no_halt_long : ∀ s, s ≤ 5 * 10 ^ 26 → ∃ c, steps s init = some c :=
  runs_of_reachesT (k := 8000000000) (by native_decide)

end Halving

end H40644
