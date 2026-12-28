import Cost

/-! # 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE: no halt in the first 6.3·10^25 steps

4,000,000,000 moves of the frame map from `Ph.g 0 1` (the run from blank tape at step 6), each a case of `next` or a
whole sweep, their exact step counts added up by `go` (`Cost.lean`) and evaluated by `native_decide` with compiled
code loaded: 63,812,659,339,329,541,263,454,254 steps without a halt. About 14 minutes; check with `check_long.sh`.
`c/framemap.c` reaches the same step count after the same number of moves. -/

namespace H151878

open TM

theorem no_halt_long : ∃ d, steps 63812659339329541263454254 init = some d :=
  runs_of_go (n := 4000000000) (by native_decide)

end H151878
