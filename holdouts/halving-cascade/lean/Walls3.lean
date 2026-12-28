import WallNine

/-!
# A long run from blank tape, wall by wall, without a halt

Written by `py/walls.py`.  Evaluated with `native_decide` on the program proved exact in `Play.lean`; `check_walls.sh` loads compiled code for it.
-/

namespace WallNine

open TM Nine

/-- `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` -/
theorem H78071_runs : ∃ c, steps H78071 10000000000000000 (blankCfg St.A) = some c :=
  H78071walls_sound (by native_decide : H78071walls 10000000000000000 = true)
#print axioms H78071_runs

end WallNine
