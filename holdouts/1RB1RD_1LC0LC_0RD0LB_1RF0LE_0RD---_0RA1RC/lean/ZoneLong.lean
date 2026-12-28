import ZoneRun

/-!
# 1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC: a halt needs more than 302 copy bits in a row

The checks of `ZoneRun.lean` for `R = 302`: the table has 100,010 zones (up to 3,480 cells), every move is checked by
running the machine on the zone, and the ages close.  For `R = 303` the check fails (the search of `py/zone.py` reaches a
halt there), so 302 is the most this argument gives.  Compiled evaluation; `check_zone.sh` loads compiled code
(about 4 minutes).
-/

namespace H172963

open TM Sea

/-- **A halt needs more than 302 copy bits in a row** from the bulk. -/
theorem halt_needs_303_copies (hh : HaltsFromBlank) :
    ∃ k s, mrun (tab 302) 302 ⟨0, u0, 44, 0⟩ k = some s ∧ s.r = 302 ∧ bit s.u s.n = false ∧
      ∃ N, TM.steps mtrans N (blankCfg .A) = some (cf dat s.u s.n ((tab 302).z s.i)) :=
  halt_needs_copies_of (by native_decide) hh

end H172963
