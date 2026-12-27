import LongRun

/-!
# No halt in the first `10^39000` steps

About ten million jumps of `LongRun.lean`, by `native_decide` with compiled code (`check_long.sh`, some minutes).  The run ends at level 129,558 or later.
-/

namespace H113170

theorem long_run : ∃ c, steps (2 * 10 ^ 39000) init = some c := no_halt_of_far (n := 20000000) (by native_decide)

end H113170

#print axioms H113170.long_run
