import RoundRun

/-!
# 1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA: no halt in the first 2^(10^8,384,490) steps

By the round map of `RoundMap.lean`: 2^26 = 67,108,864 rounds from main run 11, by halving (`fast`), evaluated by
`native_decide` with compiled code loaded (`check_long.sh`).

* `no_halt_long`: the last of these rounds alone is later than step 10^16,768,000;
* `no_halt_double`: the main run is then so much longer than the tail that, by `TailBound.lean`, the machine does not halt
  in the first 2^(10^8,384,490) steps.
-/

namespace H30875

theorem no_halt_long : ∃ c, steps longN init = some c :=
  no_halt_of_fast (f := 1000000000) (t := 26) (by native_decide : longOK = true)

theorem no_halt_double : ∃ c, steps (2 ^ longJ) init = some c :=
  no_halt_of_ratioOK (f := 1000000000) (t := 26) (by native_decide : longRatio = true)

end H30875
