import Edges

/-!
# Long runs of the nine machines from blank tape, defect by defect, without a halt

Written by `py/leaps.py`.  Evaluated with `native_decide` on the program proved exact in `Leaps.lean`; `check_leapt.sh` loads
compiled code for it.
-/

namespace Leapt

open TM Core Ground Nine

/-- `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` -/
theorem H111043_runs : ∃ c, steps H111043 1000000000000000 (blankCfg St.A) = some c :=
  H111043leaps_sound (by native_decide : H111043leaps 1000000000000000 = true)
#print axioms H111043_runs

end Leapt
