import Cost

/-!
# 1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF: no halt in the first 4·10^25 steps

`go` makes 2·10^9 moves of the block map from blank tape and adds up their exact step counts (`Cost.lean`); the
total, 4.16·10^25, is at least 4·10^25 (`native_decide`, with compiled code: `check_long.sh`).  By `runs_of_go`
the machine runs that many steps without halting.
-/

namespace H118184

open TM

theorem no_halt_long : ∃ d, steps (4 * 10 ^ 25) init = some d :=
  runs_of_go (k := 2000000000) (by native_decide)

end H118184
