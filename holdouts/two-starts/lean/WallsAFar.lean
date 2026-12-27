import WallsACore

/-!
# 1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF: no halt in the first 10^2000 steps

`native_decide` runs the block lists of `tools/lean/TM/WallBlocks.lean`; check it with `check_wall_far.sh`, which loads compiled code.
-/

namespace TwoStarts.WallsA

open TM

/-- **No halt in the first 10^2000 steps** from blank tape. -/
theorem wall_far : ∃ c, steps transX (10 ^ 2000) (blankCfg .A) = some c :=
  bound_of_wall (K := 1421) (m := 1000000) (f := 200) (k := 10 ^ 9) (by native_decide)

end TwoStarts.WallsA

#print axioms TwoStarts.WallsA.wall_kernel
#print axioms TwoStarts.WallsA.wall_far
