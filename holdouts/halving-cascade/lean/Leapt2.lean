import Edges

/-!
# Long runs of the nine machines from blank tape, defect by defect, without a halt

Written by `py/leaps.py`.  Evaluated with `native_decide` on the program proved exact in `Leaps.lean`; `check_leapt.sh` loads
compiled code for it.
-/

namespace Leapt

open TM Core Ground Nine

/-- `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` -/
theorem H144929_runs : ∃ c, steps H144929 100000000000000 (blankCfg St.A) = some c :=
  of_mir (H144929leaps_sound (by native_decide : H144929leaps 100000000000000 = true))
#print axioms H144929_runs

end Leapt
