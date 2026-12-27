import LazyCalls

/-! The simulator of `LazyCalls.lean` from blank tape. -/

namespace D1_0RA

open TM

/-- No halt in the first `10^60` steps, by the kernel alone. -/
theorem no_halt_1e60 : ∃ c, steps (10 ^ 60) init = some c := runs_of_run (f := 100000) (by decide +kernel)

/-- No halt in the first `10^500` steps, by compiled code. -/
theorem no_halt_1e500 : ∃ c, steps (10 ^ 500) init = some c := runs_of_run (f := 10 ^ 12) (by native_decide)

#print axioms no_halt_1e60
#print axioms no_halt_1e500

end D1_0RA
