import Visits
import TM.DigitPower

/-!
# No halt in the first 10^24000 steps

One run from blank tape by the program of `tools/lean/TM/DigitPower.lean`: cells and runs of words where the head works inside the
tape, and the word recursion for the visits.  It goes through every overflow of the counter, the last one at about
`1.37 * 10^15` steps, and then makes `2^40000` visits of the growing end at a time.
-/

namespace H130302

open TM TM.DigitVisit TM.DigitPower

set_option exponentiation.threshold 100000 in
theorem no_halt_10_24000 : ∃ c, steps (10 ^ 24000) init = some c :=
  far_run moves (rules := stock) (frames := stockF) (ws := [[false], [true]]) (x := { g := 40000, m := 2 ^ 40000 })
    (fuel := 100000) .A (by native_decide)

end H130302
