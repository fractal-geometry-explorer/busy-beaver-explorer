import Visits
import TM.DigitPower

/-!
# No halt in the first 10^4471 steps

One run from blank tape by the program of `tools/lean/TM/DigitPower.lean`: cells and runs of words where the head works inside the
tape, and the word recursion for the visits of the growing end.  It goes through every overflow of the counter up to the one after
about `7 * 10^4473` steps, and makes all visits before that one, more than `2^7424`.
-/

namespace H34090

open TM TM.DigitVisit TM.DigitPower

set_option exponentiation.threshold 20000 in
theorem no_halt_10_4471 : ∃ c, steps (10 ^ 4471) init = some c :=
  far_run moves (rules := stock) (frames := stockF) (ws := [[false], [true]]) (x := { m := 2 ^ 14000, k := 2 ^ 7424, g := 4 })
    (fuel := 100000) .A (by native_decide)

end H34090
