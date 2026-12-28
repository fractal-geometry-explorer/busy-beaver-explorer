import Leg8Data
import Leg9Data

/-! Leg 9 of the long run (written by `py/legs.py`, checked by `check_long.sh`). -/

namespace H124869

theorem leg9 : run 8000000000 x8 0 = (true, x9, 124001444404) := by native_decide

end H124869
