import Far.Part1
import Far.Part2
import Far.Part3
import Far.Part4
import Far.Part5
import Far.Part6
import Far.Part7
import Far.Part8

/-!
# No halt in the first `10^30,000,000` steps

The first 32,334 jumps of `LongRun.lean` lead to level 2,035.  From there the levels up to 100,000,001 are followed on short numbers
(`ShortDef.lean`), in eight parts (`Far/`), by `native_decide` with compiled code (`check_far.sh`, 25 minutes on four cores).  Level `i` has a tape of about
`2^(i+3)` cells.
-/

set_option autoImplicit false

namespace H113170.Short

open DM

theorem part0 : meets 2035 2059 40000 start = true := by native_decide

/-- The run reaches level 100,000,001. -/
theorem reaches : To start (Lev 100000001 34217725) :=
  (meets_to _ _ part0).trans <| (levels_to _ _ _ _ _ part1).trans <| (levels_to _ _ _ _ _ part2).trans <|
  (levels_to _ _ _ _ _ part3).trans <| (levels_to _ _ _ _ _ part4).trans <| (levels_to _ _ _ _ _ part5).trans <|
  (levels_to _ _ _ _ _ part6).trans <| (levels_to _ _ _ _ _ part7).trans (levels_to _ _ _ _ _ part8)

theorem far_run : ∃ c, steps (2 * 10 ^ 30000000) init = some c :=
  no_halt_of_level_ten (i := 100000001) (k := 10000000) (by decide) (by decide) (by decide) reaches

end H113170.Short

#print axioms H113170.Short.far_run
