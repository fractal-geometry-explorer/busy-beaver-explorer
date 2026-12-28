import Leg5Data
import Leg6Data

/-! Leg 6 of the long run (written by `py/legs.py`, checked by `check_long.sh`). -/

namespace H124869

theorem leg6 : run 8000000000 x5 0 = (true, x6, 123997773284) := by native_decide

end H124869
