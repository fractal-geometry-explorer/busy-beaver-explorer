import Edges

/-!
# Long runs of the nine machines from blank tape, defect by defect, without a halt

Written by `py/leaps.py`.  Evaluated with `native_decide` on the program proved exact in `Leaps.lean`; `check_leapt.sh` loads
compiled code for it.
-/

namespace Leapt

open TM Core Ground Nine

/-- `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` -/
theorem H5380_runs : ∃ c, steps H5380 1000000000000000 (blankCfg St.A) = some c :=
  H5380leaps_sound (by native_decide : H5380leaps 1000000000000000 = true)
#print axioms H5380_runs

end Leapt
