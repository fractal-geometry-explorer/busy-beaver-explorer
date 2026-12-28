import Replay
import Leg1Data

/-! Leg 1 of the long run (written by `py/legs.py`, checked by `check_long.sh`). -/

namespace H124869

theorem leg1 : run 8000000000 start 0 = (true, x1, 124000506601) := by native_decide

end H124869
