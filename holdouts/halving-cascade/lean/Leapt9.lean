import Edges

/-!
# Long runs of the nine machines from blank tape, defect by defect, without a halt

Written by `py/leaps.py`.  Evaluated with `native_decide` on the program proved exact in `Leaps.lean`; `check_leapt.sh` loads
compiled code for it.
-/

namespace Leapt

open TM Core Ground Nine

/-- `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` -/
theorem H28668_runs : ∃ c, steps H28668 1000000000000000 (blankCfg St.A) = some c :=
  H28668leaps_sound (by native_decide : H28668leaps 1000000000000000 = true)
#print axioms H28668_runs

end Leapt
