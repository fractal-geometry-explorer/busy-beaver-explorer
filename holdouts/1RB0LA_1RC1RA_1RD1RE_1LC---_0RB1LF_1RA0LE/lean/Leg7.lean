import Leg6Data
import Leg7Data

/-! Leg 7 of the long run (written by `py/legs.py`, checked by `check_long.sh`). -/

namespace H124869

theorem leg7 : run 8000000000 x6 0 = (true, x7, 123998210831) := by native_decide

end H124869
