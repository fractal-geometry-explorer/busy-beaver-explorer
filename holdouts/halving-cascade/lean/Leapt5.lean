import Edges

/-!
# Long runs of the nine machines from blank tape, defect by defect, without a halt

Written by `py/leaps.py`.  Evaluated with `native_decide` on the program proved exact in `Leaps.lean`; `check_leapt.sh` loads
compiled code for it.
-/

namespace Leapt

open TM Core Ground Nine

/-- `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` -/
theorem H173888_runs : ∃ c, steps H173888 1000000000000000 (blankCfg St.A) = some c :=
  H173888leaps_sound (by native_decide : H173888leaps 1000000000000000 = true)
#print axioms H173888_runs

end Leapt
