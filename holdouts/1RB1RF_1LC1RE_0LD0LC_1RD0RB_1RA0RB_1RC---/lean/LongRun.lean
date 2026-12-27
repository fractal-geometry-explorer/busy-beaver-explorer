import Long

/-!
# 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---: a long run

46,000 rounds of the machine's map with compiled code (`check_long.sh`, about 16 minutes), each a jump over all the
regular steps up to the next anomaly or collision and one step of the map.  They count at least 2^350000 steps.
-/

namespace H152797

open TM

theorem far_native : farBits 46000 350000 = true := by native_decide

/-- **No halt in the first `2^350000` steps from blank tape.** -/
theorem no_halt_long : ∃ c, steps (2 ^ 350000) init = some c := runs_of_far _ _ far_native

end H152797

#print axioms H152797.no_halt_long
