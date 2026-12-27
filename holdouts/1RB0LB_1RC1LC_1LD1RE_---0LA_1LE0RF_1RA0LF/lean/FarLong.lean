import FarRun

/-!
# 1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF: no halt in the first 10^18 steps

By the run on blocks of `TM/CarryRun.lean`, evaluated by `native_decide` with compiled code loaded: `check_far.sh`.
-/

namespace H111009

theorem far_no_halt : ∃ c, steps farN init = some c :=
  TM.CarryRun.run_ok (by native_decide : farCheck = true)

end H111009
