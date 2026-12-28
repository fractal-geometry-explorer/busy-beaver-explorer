import Detour

/-!
# A long run from blank tape, wall by wall, without a halt

Written by `py/walls.py`.  Evaluated with `native_decide` on the program proved exact in `Play.lean`; `check_walls.sh` loads compiled code for it.
-/

namespace Detour

open TM Nine

/-- `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` -/
theorem H28668_runs : ∃ c, steps H28668 3000000000000000 (blankCfg St.A) = some c :=
  H28668walls_sound (by native_decide : H28668walls 3000000000000000 = true)
#print axioms H28668_runs

end Detour
