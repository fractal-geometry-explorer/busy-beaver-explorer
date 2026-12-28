import WallNine

/-!
# A long run from blank tape, wall by wall, without a halt

Written by `py/walls.py`.  Evaluated with `native_decide` on the program proved exact in `Play.lean`; `check_walls.sh` loads compiled code for it.
-/

namespace WallNine

open TM Nine

/-- `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` -/
theorem H51276_runs : ∃ c, steps H51276 10000000000000000 (blankCfg St.A) = some c :=
  H51276walls_sound (by native_decide : H51276walls 10000000000000000 = true)
#print axioms H51276_runs

end WallNine
