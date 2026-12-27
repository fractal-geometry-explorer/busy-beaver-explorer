import Replay
import Width

/-! The run of `Width.lean` from blank tape. -/

namespace H100726

open TM

/-- No halt in the first `10^190` steps, by compiled code (10,000 nodes). -/
theorem no_halt_1e190 : ∃ c, steps (10 ^ 190) init = some c :=
  runs_of_wide T_ok cls_ok (arrives_node T_ok arrive_ok).1 (arrives_node T_ok arrive_ok).2.2 (n := 10000) (by native_decide)

end H100726
