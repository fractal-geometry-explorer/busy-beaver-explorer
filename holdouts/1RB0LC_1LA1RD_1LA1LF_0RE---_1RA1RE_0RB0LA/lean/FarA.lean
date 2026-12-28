import WallWalk

/-!
# No halt in the first 2.5 * 10^13 steps

The first 2,500,000 visits to the left end, from blank tape (`WallWalk.lean`): 25,282,618,560,194 steps are counted.  Compiled code; run it with
`check_far.sh`.
-/

namespace H124153

open TM

theorem runs_far : ∃ c, steps (25 * 10 ^ 12) init = some c := Far.far_runs Far.reach_A (f := 2500000) (by native_decide)

#print axioms runs_far

end H124153
