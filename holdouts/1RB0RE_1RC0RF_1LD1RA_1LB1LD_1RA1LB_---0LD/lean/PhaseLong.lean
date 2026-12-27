import PhaseRun

/-!
# 1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD: no halt in the first 10^11,817,000 steps

By the phase map of `PhaseMap.lean`: 2^25 = 33,554,432 phases from gap 24, by halving (`fast`), evaluated by
`native_decide` with compiled code loaded (`check_long.sh`; about 2 minutes and 7 GB).
-/

namespace H66128

theorem no_halt_long : ∃ c, steps longN init = some c :=
  no_halt_of_fast (f := 10000) (t := 25) (by native_decide : longOK = true)

end H66128
