import Leg3Data
import Leg4Data

/-! Leg 4 of the long run (written by `py/legs.py`, checked by `check_long.sh`). -/

namespace H124869

theorem leg4 : run 8000000000 x3 0 = (true, x4, 123996789177) := by native_decide

end H124869
