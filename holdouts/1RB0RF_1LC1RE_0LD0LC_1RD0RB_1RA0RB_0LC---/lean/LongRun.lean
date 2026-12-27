import Long

/-!
# 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---: a long run

80,000 rounds of the machine's map with compiled code (`check_long.sh`, about 24 minutes), each a jump over all the
regular steps up to the next anomaly or collision and one step of the map.  They count at least 2^290000 steps.
-/

namespace H67116

open TM

theorem far_native : farBits 80000 290000 = true := by native_decide

/-- **No halt in the first `2^290000` steps from blank tape.** -/
theorem no_halt_long : ∃ c, steps (2 ^ 290000) init = some c := runs_of_far _ _ far_native

end H67116

#print axioms H67116.no_halt_long
