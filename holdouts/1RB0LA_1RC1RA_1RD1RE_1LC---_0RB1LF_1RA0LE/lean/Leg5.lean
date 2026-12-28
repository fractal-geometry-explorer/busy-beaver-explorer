import Leg4Data
import Leg5Data

/-! Leg 5 of the long run (written by `py/legs.py`, checked by `check_long.sh`). -/

namespace H124869

theorem leg5 : run 8000000000 x4 0 = (true, x5, 124001076452) := by native_decide

end H124869
