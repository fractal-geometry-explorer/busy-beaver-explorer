import WallNine

/-!
# A long run from blank tape, wall by wall, without a halt

Written by `py/walls.py`.  Evaluated with `native_decide` on the program proved exact in `Play.lean`; `check_walls.sh` loads compiled code for it.
-/

namespace WallNine

open TM Nine

/-- `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` -/
theorem H144929_runs : ∃ c, steps H144929 1000000000000000 (blankCfg St.A) = some c :=
  H144929walls_sound (by native_decide : H144929walls 1000000000000000 = true)
#print axioms H144929_runs

end WallNine
