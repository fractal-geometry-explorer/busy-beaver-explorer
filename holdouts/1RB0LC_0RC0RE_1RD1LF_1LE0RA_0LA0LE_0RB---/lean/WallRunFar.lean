import WallRun

/-!
# 1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---: no halt in the first 10^5000 steps

Written by `py/gen_wallrun.py` in the folder of 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---; do not edit by hand.
The run of `WallRun.lean` taken further, checked by `check_wall_far.sh` with compiled code loaded (about 20 minutes).
-/

namespace H123261

theorem wall_far : ∃ c, steps (10 ^ 5000) init = some c :=
  bound_of_wall (K := 3550) (m := 1000000) (f := 200) (k := 10 ^ 9) (by native_decide)

end H123261
