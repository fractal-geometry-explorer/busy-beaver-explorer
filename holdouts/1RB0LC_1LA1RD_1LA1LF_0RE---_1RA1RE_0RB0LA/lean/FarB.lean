import WallWalk

/-!
# The second machine: no halt in the first 4 * 10^12 steps

The same as `FarA.lean`, for the table started in state `B`: 1,000,000 visits to the left end, 4,620,051,698,454 steps counted.
-/

namespace H107251

open TM

theorem runs_far : ∃ c, steps trans (4 * 10 ^ 12) (blankCfg .A) = some c :=
  runs_of_table (H124153.Far.far_runs H124153.Far.reach_B (f := 1000000) (K := 4 * 10 ^ 12) (by native_decide))

#print axioms runs_far

end H107251
