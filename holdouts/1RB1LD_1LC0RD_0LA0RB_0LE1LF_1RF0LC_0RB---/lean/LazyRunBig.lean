import LazyCalls

/-! The simulator of `LazyCalls.lean` from blank tape, a run of some minutes (`check_lazy.sh`). -/

namespace H11545

open TM

/-- No halt in the first `10^5000` steps, by compiled code. -/
theorem no_halt_1e5000 : ∃ c, steps (10 ^ 5000) init = some c := runs_of_run (f := 10 ^ 12) (by native_decide)

#print axioms no_halt_1e5000

end H11545
