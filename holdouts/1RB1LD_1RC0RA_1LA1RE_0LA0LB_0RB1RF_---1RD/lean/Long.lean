import Cost

/-!
# 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD: no halt in the first 10^5900 steps

`runC` applies `J` (the counter map with its three loops jumped) 2·10^8 times from `X 2 0 2` (blank tape after 29
steps) and adds up the exact step counts; their total is at least 10^5900 (`native_decide`, with compiled code:
`check_long.sh`, about 10 minutes).  By `runs_of_reachesT` the machine runs that many steps without halting.
-/

namespace H28830

open TM

theorem no_halt_long : ∀ s, s ≤ 10 ^ 5900 → ∃ c, steps s init = some c :=
  runs_of_reachesT (k := 200000000) (by native_decide)

end H28830
