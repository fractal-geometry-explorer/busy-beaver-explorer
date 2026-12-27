import Edges

/-!
# Long runs of the nine machines from blank tape, defect by defect, without a halt

Written by `py/leaps.py`.  Evaluated with `native_decide` on the program proved exact in `Leaps.lean`; `check_leapt.sh` loads
compiled code for it.
-/

namespace Leapt

open TM Core Ground Nine

/-- `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` -/
theorem H51276_runs : ∃ c, steps H51276 1000000000000000 (blankCfg St.A) = some c :=
  H51276leaps_sound (by native_decide : H51276leaps 1000000000000000 = true)
#print axioms H51276_runs

end Leapt
