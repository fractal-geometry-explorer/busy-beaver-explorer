import WallNine

/-!
# A long run from blank tape, wall by wall, without a halt

Written by `py/walls.py`.  Evaluated with `native_decide` on the program proved exact in `Play.lean`; `check_walls.sh` loads compiled code for it.
-/

namespace WallNine

open TM Nine

/-- `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` -/
theorem H5380_runs : ∃ c, steps H5380 100000000000000000 (blankCfg St.A) = some c :=
  H5380walls_sound (by native_decide : H5380walls 100000000000000000 = true)
#print axioms H5380_runs

end WallNine
