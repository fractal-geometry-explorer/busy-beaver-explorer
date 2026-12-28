import Leg1Data
import Leg2Data

/-! Leg 2 of the long run (written by `py/legs.py`, checked by `check_long.sh`). -/

namespace H124869

theorem leg2 : run 8000000000 x1 0 = (true, x2, 123998771139) := by native_decide

end H124869
