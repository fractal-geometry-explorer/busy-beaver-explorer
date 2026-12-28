import WallNine

/-!
# A long run from blank tape, wall by wall, without a halt

Written by `py/walls.py`.  Evaluated with `native_decide` on the program proved exact in `Play.lean`; `check_walls.sh` loads compiled code for it.
-/

namespace WallNine

open TM Nine

/-- `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` -/
theorem H25733_runs : ∃ c, steps H25733 100000000000000000 (blankCfg St.A) = some c :=
  H25733walls_sound (by native_decide : H25733walls 100000000000000000 = true)
#print axioms H25733_runs

end WallNine
