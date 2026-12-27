import Cost

/-! # 1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---: no halt in the first 6.1·10^26 steps

2,000,000,000 rounds of the cascade map from [1, 1] (the run from blank tape), their exact step counts added up by
`go` (`Cost.lean`) and evaluated by `native_decide` with compiled code loaded: 610,453,046,200,560,644,716,699,625
steps without a halt. About 11 minutes; check with `check_long.sh`. `c/steps.c` computes the same number. -/

namespace H95916

open TM

theorem no_halt_long : ∃ d, steps 610453046200560644716699625 init = some d :=
  runs_of_go (k := 2000000000) (by native_decide)

end H95916
