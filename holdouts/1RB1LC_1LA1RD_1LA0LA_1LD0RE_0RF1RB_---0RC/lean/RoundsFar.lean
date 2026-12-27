import Rounds

/-!
# 43 rounds from blank tape: no halt in the first 10^144000 steps

The same computation as in `Rounds.lean`, taken seven rounds further (5,379,220 cells at the end).  It takes about four
minutes and 2.5 GB, so it is checked by `check_far.sh` and not by `check.sh`.
-/

namespace H148028

open TM

set_option exponentiation.threshold 200000 in
set_option maxHeartbeats 0 in
/-- **No halt in the first 10^144000 steps** (43 rounds; compiled evaluation). -/
theorem no_halt_farther : ∃ c, steps (10 ^ 144000) init = some c :=
  far_of (K := 43) (by native_decide)

end H148028
