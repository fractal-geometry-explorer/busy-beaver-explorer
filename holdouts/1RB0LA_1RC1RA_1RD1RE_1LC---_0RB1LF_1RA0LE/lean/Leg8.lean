import Leg7Data
import Leg8Data

/-! Leg 8 of the long run (written by `py/legs.py`, checked by `check_long.sh`). -/

namespace H124869

theorem leg8 : run 8000000000 x7 0 = (true, x8, 124001693004) := by native_decide

end H124869
