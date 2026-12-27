import Edges

/-!
# Long runs of the nine machines from blank tape, defect by defect, without a halt

Written by `py/leaps.py`.  Evaluated with `native_decide` on the program proved exact in `Leaps.lean`; `check_leapt.sh` loads
compiled code for it.
-/

namespace Leapt

open TM Core Ground Nine

/-- `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` -/
theorem H25733_runs : ∃ c, steps H25733 1000000000000000 (blankCfg St.A) = some c :=
  of_mir (H25733leaps_sound (by native_decide : H25733leaps 1000000000000000 = true))
#print axioms H25733_runs

end Leapt
