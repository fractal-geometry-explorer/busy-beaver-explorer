import LeapRun

/-!
# 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD: no halt in the first 10^216,000 steps

5,000,009 leaps of the sample map (`Leap.lean`) from `(7, 1, 0)`, more than 615,000 rounds, evaluated by
`native_decide` with compiled code loaded (`check_long.sh`).
-/

namespace H26350

/-- The first 5,000,009 leaps do not halt, and the B phase that follows is still running at step `10^216,000`. -/
theorem leap_long : (∃ p, leaps 5000009 (7, 1, false) = some p) ∧ ∃ c, steps farN init = some c :=
  no_halt_of_leaps (by native_decide : farOK = true)

end H26350
