import MapLong

/-!
# 1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---: the rebuild map to rebuild 9,500, by compiled code

By `native_decide` (trusts Lean's compiler).  Check it with compiled code loaded: `lean/check_far.sh`.
-/

namespace H4320

open TM

/-- 9,497 rebuilds from the third single block. -/
theorem map_native : farMap 1000000 9496 1277927 = true := by native_decide

/-- No halt in the first `2^1277927` steps (more than 10^384,694). -/
theorem far_map_native : ∃ c, steps (2 ^ 1277927) init = some c := far_map map_native

end H4320
#print axioms H4320.far_map_native
