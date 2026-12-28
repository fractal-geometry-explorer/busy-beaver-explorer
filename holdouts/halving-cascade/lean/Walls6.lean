import WallNine

/-!
# A long run from blank tape, wall by wall, without a halt

Written by `py/walls.py`.  Evaluated with `native_decide` on the program proved exact in `Play.lean`; `check_walls.sh` loads compiled code for it.
-/

namespace WallNine

open TM Nine

/-- `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` -/
theorem H129932_runs : ∃ c, steps H129932 10000000000000000 (blankCfg St.A) = some c :=
  H129932walls_sound (by native_decide : H129932walls 10000000000000000 = true)
#print axioms H129932_runs

end WallNine
