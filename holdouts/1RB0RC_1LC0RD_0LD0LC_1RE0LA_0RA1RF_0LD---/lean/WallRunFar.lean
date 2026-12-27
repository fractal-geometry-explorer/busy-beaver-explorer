import WallRun

/-!
# 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---: no halt in the first 10^2000 steps

Written by `py/gen_wallrun.py` in the folder of 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---; do not edit by hand.
The run of `WallRun.lean` taken further, checked by `check_wall_far.sh` with compiled code loaded (about two minutes).
-/

namespace H168729

theorem wall_far : ∃ c, steps (10 ^ 2000) init = some c :=
  bound_of_wall (K := 1420) (m := 1000000) (f := 200) (k := 10 ^ 9) (by native_decide)

end H168729
