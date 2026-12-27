import Cost

/-!
# BMO problem 8: no halt in the first 7·10^27 steps

`go` runs 2·10^9 rounds of the round map from blank tape and adds up their exact step counts (`Cost.lean`); the
total, 7.42·10^27, is at least 7·10^27 (`native_decide`, with compiled code: `check_long.sh`).  By `runs_of_go` the
machine runs that many steps without halting.
-/

namespace H12891

open TM

theorem no_halt_long : ∃ d, steps (7 * 10 ^ 27) init = some d :=
  runs_of_go (k := 2000000000) (by native_decide)

end H12891
