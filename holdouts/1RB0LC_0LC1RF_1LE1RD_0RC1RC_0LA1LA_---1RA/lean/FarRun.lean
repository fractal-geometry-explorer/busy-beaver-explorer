import Far

/-!
# 1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA: no halt in the first `10^50,000,000` steps

The orbit of the map followed until both numbers have 25 million decimal digits (`Far.lean`), by `native_decide` with compiled code
(`check_far.sh`, 97 minutes).
-/

namespace H13743

open TM

theorem no_halt_far : ∃ c, steps (10 ^ 50000000) init = some c :=
  no_halt_of_far (r := 12) (B := 83048300) (n := 1000) (by native_decide)

end H13743

#print axioms H13743.no_halt_far
