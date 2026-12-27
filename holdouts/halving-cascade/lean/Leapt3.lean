import Edges

/-!
# Long runs of the nine machines from blank tape, defect by defect, without a halt

Written by `py/leaps.py`.  Evaluated with `native_decide` on the program proved exact in `Leaps.lean`; `check_leapt.sh` loads
compiled code for it.
-/

namespace Leapt

open TM Core Ground Nine

/-- `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` -/
theorem H78071_runs : ∃ c, steps H78071 1000000000000000 (blankCfg St.A) = some c :=
  H78071leaps_sound (by native_decide : H78071leaps 1000000000000000 = true)
#print axioms H78071_runs

end Leapt
