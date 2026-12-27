import Long

/-!
# 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---: a long run

1,500,000 rounds of the machine's map with compiled code (`check_long.sh`, about 21 minutes), each a jump over all the
regular steps up to the next anomaly or collision and one step of the map.  They count at least 2^13000 steps.
-/

namespace H98225

open TM

theorem far_native : farBits 1500000 13000 = true := by native_decide

/-- **No halt in the first `2^13000` steps from blank tape.** -/
theorem no_halt_long : ∃ c, steps (2 ^ 13000) init = some c := runs_of_far _ _ far_native

end H98225

#print axioms H98225.no_halt_long
