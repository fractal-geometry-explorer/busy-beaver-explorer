import Long

/-!
# 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---: a long run

26,500 rounds of the machine's map with compiled code (`check_long.sh`, about 18 minutes), each a jump over all the
regular steps up to the next anomaly or collision and one step of the map.  They count at least 2^1000000 steps.
-/

namespace H70169

open TM

theorem far_native : farBits 26500 1000000 = true := by native_decide

/-- **No halt in the first `2^1000000` steps from blank tape.** -/
theorem no_halt_long : ∃ c, steps (2 ^ 1000000) init = some c := runs_of_far _ _ far_native

end H70169

#print axioms H70169.no_halt_long
