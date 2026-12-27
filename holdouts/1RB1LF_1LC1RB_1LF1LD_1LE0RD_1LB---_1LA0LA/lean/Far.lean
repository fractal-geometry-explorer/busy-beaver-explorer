import Visits
import TM.DigitPower

/-!
# No halt in the first 10^24000 steps

One run from blank tape by the program of `tools/lean/TM/DigitPower.lean`: cells and runs of words where the head works inside the
tape, and the word recursion for the visits of the growing end.  It goes through every overflow of the counter, the last one
after about `3 * 10^297` steps, with the whole way of the head back out of it, and then makes `2^40000` visits at a time.
-/

namespace H9123

open TM TM.DigitVisit TM.DigitPower

set_option exponentiation.threshold 100000 in
theorem no_halt_10_24000 : ∃ c, steps (10 ^ 24000) init = some c :=
  far_run moves (rules := stock) (frames := stockF) (ws := [[false], [true]]) (x := { m := 2 ^ 40000, k := 2 ^ 40000 })
    (fuel := 1000000) .A (by native_decide)

end H9123
