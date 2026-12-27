import Leap

/-! # Ten million moves of both holdouts with this table, without a halt

Evaluated with `native_decide`; `check_far.sh` loads compiled code for it (about 4 minutes). -/

namespace H40254

open TM

/-- **`1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` does not halt within 2^55,380 steps**, more than 10^16,670. -/
theorem blank_native : ∃ c, steps (2 ^ 55380) init = some c := blank_far (f := 10000000) (by native_decide)

/-- **`1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` does not halt within 2^55,870 steps**, more than 10^16,818. -/
theorem sister_native : ∃ c, TM.steps sis (2 ^ 55870) (blankCfg .A) = some c := sister_far (f := 10000000) (by native_decide)

#print axioms blank_native
#print axioms sister_native

end H40254
