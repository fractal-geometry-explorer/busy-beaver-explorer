import QueueRun

/-! # No halt in the first 10^30 steps, started in state D

This is `1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB` (`Siblings.lean`). The run of `QueueBlank.lean` with 18,000,000 cycles in place of
1,000,000, by compiled evaluation (`native_decide`). Check with `check_far.sh`. -/

namespace H29687

open TM

theorem far30_D : ∃ c, steps (10 ^ 30) (blankCfg .D) = some c :=
  countsTo_spec (goal := 21905712) (r := 18000000) (by native_decide)

end H29687

#print axioms H29687.far30_D
