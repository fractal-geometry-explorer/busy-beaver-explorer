import LongRun

/-!
# No halt in the first 10^360 steps

The simulator of `LongRun.lean`, proved there, run for 15 million operations by `native_decide` (about 100 seconds).
-/

namespace H25899

open TM

theorem long_run : ∃ t c, 10 ^ 360 ≤ t ∧ steps t init = some c :=
  steps_of_reaches (n := 15000000) (by native_decide)

end H25899

#print axioms H25899.long_run
