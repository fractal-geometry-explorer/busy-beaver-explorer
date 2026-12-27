import Cost

/-!
# 1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE: no halt in the first 2·10^27 steps

`runC` follows the phase map for 8·10^9 phases from blank tape and adds up the bounce step counts; their total is at
least 2·10^27 (`native_decide`, with compiled code: `check_long.sh`, about 25 minutes).  By `runs_of_reachesT` the
machine runs that many steps without halting.
-/

namespace H137865

open TM

theorem no_halt_long : ∀ s, s ≤ 2 * 10 ^ 27 → ∃ c, steps s init = some c :=
  runs_of_reachesT (k := 8000000000) (by native_decide)

end H137865
