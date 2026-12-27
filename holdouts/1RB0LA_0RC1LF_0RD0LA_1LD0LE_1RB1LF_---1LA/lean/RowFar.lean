import RowRun

/-!
# No halt in 10^16 steps

The program of `RowRun.lean` on 2,043 periods of the signal (10,462,592 rounds), by compiled evaluation.  Run it with
`check_big.sh`; it is not part of `check.sh`.
-/

namespace H45336

open TM

set_option maxHeartbeats 0 in  -- the evaluation counts as heartbeats
/-- From blank tape the machine makes 10^16 steps without a halt. -/
theorem runs_e16 : ∃ c, steps (10 ^ 16) init = some c :=
  runs_of_check (fuel := 1000000000) (n := 2043) (by native_decide) (le_tri (by decide +kernel))

end H45336
