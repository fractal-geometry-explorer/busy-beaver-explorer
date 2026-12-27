import Machine

/-!
# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: every move flips the cell it reads

Written by hand.  A 0 is always overwritten by a 1 and a 1 by a 0.  So on the way from the blank tape a cell holds a 1
exactly when the head has left it an odd number of times.
-/

namespace H112382

open TM

theorem flips (s : St) (b w : Bool) (d : Dir) (s' : St) (h : trans s b = some (w, d, s')) : w = !b := by
  cases s <;> cases b <;> simp_all [trans]

end H112382
