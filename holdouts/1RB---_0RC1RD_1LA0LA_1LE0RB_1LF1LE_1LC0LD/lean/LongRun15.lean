import LongRun

/-!
# No halt in the first 10^15 steps

About a quarter of an hour of compiled evaluation (`native_decide`), so `check.sh` leaves it out; it is checked by
`python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py 1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD long`.
-/

namespace H50114

open TM

theorem blank_runs_1e15 : ∃ c, steps (10 ^ 15) init = some c :=
  runs_of_far (ks := [14, 11, 8, 6]) (f := 10 ^ 9) (by native_decide)

end H50114
