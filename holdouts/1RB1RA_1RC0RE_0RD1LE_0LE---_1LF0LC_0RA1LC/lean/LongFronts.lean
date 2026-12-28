import Fronts

/-!
# No halt in 10^100 steps

The program of `Fronts.lean`, run by compiled code (`check_long.sh`, some minutes).
-/

namespace H23160

open TM

theorem long_run : ∃ c, TM.steps trans (10 ^ 100) (blankCfg .A) = some c := longRun_ok (by native_decide)

#print axioms long_run

end H23160
