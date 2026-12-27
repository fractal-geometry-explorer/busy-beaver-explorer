import RunMapProof

/-! No halt in the first 10^13 steps, by running the program of `RunMap.lean`.  Checked by `check_long.sh` (compiled code). -/

namespace H8646

open TM

theorem no_halt_1e13 : ∃ c, steps (10 ^ 13) init = some c := go_blank (10 ^ 13) (10 ^ 11) (by native_decide)

end H8646
