import Linear

/-!
# 1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB halts

The calculation follows 2^27 letters.  The halt is about 82 million levels (pairs or single 0 cells) into the right side.
-/

namespace H143478

theorem halts : HaltsFromBlank := halts_of_go 21 (by native_decide)

end H143478

#print axioms H143478.halts
