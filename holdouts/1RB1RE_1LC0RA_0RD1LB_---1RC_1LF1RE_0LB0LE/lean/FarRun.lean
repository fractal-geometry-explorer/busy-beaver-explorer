import Far

/-!
# 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE: no halt in the first `10^100,000,000` steps

The orbit of `Map.lean` followed until both numbers have 50 million decimal digits (`Far.lean`), by `native_decide` with compiled code
(`check_far.sh`, 12 minutes).
-/

namespace H107208

open TM

theorem no_halt_far : ∃ c, steps (10 ^ 100000000) init = some c :=
  no_halt_of_far (e := 50000000) (B := 166096405) (n := 200) (by decide) (by native_decide)

end H107208

#print axioms H107208.no_halt_far
