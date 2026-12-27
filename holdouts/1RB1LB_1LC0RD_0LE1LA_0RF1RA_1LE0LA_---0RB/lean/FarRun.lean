import FastTrips

/-!
# No halt in the first 10^14 steps

Evaluated by compiled code (`check_far.sh`, about 14 minutes; not part of `check.sh`). The program and its proof are in `FastTrips.lean`.
-/

namespace H696

theorem no_halt_1e14 : ∃ c, steps (10 ^ 14) init = some c := far_ok (by native_decide)

end H696
