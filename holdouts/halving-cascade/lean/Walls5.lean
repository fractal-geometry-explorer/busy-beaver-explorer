import WallNine

/-!
# A long run from blank tape, wall by wall, without a halt

Written by `py/walls.py`.  Evaluated with `native_decide` on the program proved exact in `Play.lean`; `check_walls.sh` loads compiled code for it.
-/

namespace WallNine

open TM Nine

/-- `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` -/
theorem H173888_runs : ∃ c, steps H173888 10000000000000000 (blankCfg St.A) = some c :=
  H173888walls_sound (by native_decide : H173888walls 10000000000000000 = true)
#print axioms H173888_runs

end WallNine
