import Machine

/-!
# 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---: every move flips the cell it reads

Written by hand.  A 0 is always overwritten by a 1 and a 1 by a 0.  So on the way from the blank tape a cell holds a 1
exactly when the head has left it an odd number of times.
-/

namespace H69718

open TM

theorem flips (s : St) (b w : Bool) (d : Dir) (s' : St) (h : trans s b = some (w, d, s')) : w = !b := by
  cases s <;> cases b <;> simp_all [trans]

end H69718
