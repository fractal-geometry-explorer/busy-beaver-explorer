import Leg2Data
import Leg3Data

/-! Leg 3 of the long run (written by `py/legs.py`, checked by `check_long.sh`). -/

namespace H124869

theorem leg3 : run 8000000000 x2 0 = (true, x3, 123999723965) := by native_decide

end H124869
