import RealRun

/-!
# 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA: 200,000 proved rounds of the real run

Evaluated by compiled code (`check_big.sh`).
-/

namespace H179721

open Rd

/-- No halt in the first `2 ^ 116900` steps, more than `10 ^ 35190`. -/
theorem long_200000 : ∃ c, steps (2 ^ 116900) init = some c := long_run (k := 200000) (by native_decide)

end H179721
