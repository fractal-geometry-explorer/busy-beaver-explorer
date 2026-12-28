import GoProof

/-!
# No halt in the first 10^27 steps

`go` (`lean/GoRun.lean`) run from the first frame `D> 0 (10)^2` until its count of steps, a lower bound, passes 10^27:
about 2 * 10^9 frames.  Evaluated by compiled code (`lean/check_long.sh`).
-/

namespace H131324

theorem no_halt_1e27 : ∃ c, steps (10 ^ 27) init = some c :=
  go_blank (10 ^ 27) (10 ^ 11) (by native_decide)

end H131324
