import WallNine

/-!
# A long run from blank tape, wall by wall, without a halt

Written by `py/walls.py`.  Evaluated with `native_decide` on the program proved exact in `Play.lean`; `check_walls.sh` loads compiled code for it.
-/

namespace WallNine

open TM Nine

/-- `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` -/
theorem H111043_runs : ∃ c, steps H111043 10000000000000000 (blankCfg St.A) = some c :=
  H111043walls_sound (by native_decide : H111043walls 10000000000000000 = true)
#print axioms H111043_runs

end WallNine
