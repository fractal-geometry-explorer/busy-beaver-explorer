import Rebuild

/-!
# 1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---: many rebuilds, by compiled evaluation
-/

namespace H95121

open TM

/-- 100,000 rebuilds: no halt in the first `2^850000` steps (more than 10^255,000). -/
theorem far_native : ∃ c, steps (2 ^ 850000) init = some c := far_run (n := 99999) (by native_decide)

end H95121
#print axioms H95121.next_none_iff
#print axioms H95121.halts_needs_low
#print axioms H95121.far_kernel
#print axioms H95121.far_native
