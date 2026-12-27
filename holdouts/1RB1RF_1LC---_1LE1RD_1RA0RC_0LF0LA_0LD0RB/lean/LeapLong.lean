import LeapRun

/-!
# 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB: no halt in the first 10^269,000 steps

7,000,003 leaps of the left-end map (`Leap.lean`) from `D(3, 0)`, a little more than 375,156 epochs, evaluated by
`native_decide` with compiled code loaded (`check_long.sh`).
-/

namespace H132148

/-- The first 7,000,003 leaps do not halt, and the drain that follows is still running at step `10^269,000`. -/
theorem leap_long : (∃ x, leaps 7000003 (.D, 3, 0) = some x) ∧ ∃ c, steps farN init = some c :=
  no_halt_of_leaps (by native_decide : farOK = true)

end H132148
