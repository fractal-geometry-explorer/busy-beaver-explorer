import Cost

/-! # 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD: no halt in the first 5.2·10^25 steps

4,000,000,000 jumps of the frame map from `Ph.z 0 0 2` (the run from blank tape at step 2), each a whole sweep, a
whole zigzag or one case of `next` (the jumps of `Jump.lean`), their exact step counts added up by `go`
(`Cost.lean`) and evaluated by `native_decide` with compiled code loaded: 51,708,478,781,070,741,743,872,231 steps
without a halt. About 15 minutes; check with `check_long.sh`. `c/frun.c run 4000000000` prints the same step count. -/

namespace H97525

open TM

theorem no_halt_long : ∃ d, steps 51708478781070741743872231 init = some d :=
  runs_of_go (n := 4000000000) (by native_decide)

end H97525
