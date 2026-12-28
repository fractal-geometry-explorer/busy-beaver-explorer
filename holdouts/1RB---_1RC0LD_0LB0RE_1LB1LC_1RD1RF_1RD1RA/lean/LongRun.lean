import Long

/-!
# No halt in the first 10^20000 steps

The evaluation of the run of `Long.lean`, by compiled code (`native_decide`): about 110 million moves.  Checked by
`check_far.sh`, not by `check.sh`.
-/

namespace H68492.Long

open TM H68492

theorem no_halt_far : ∃ d, steps (10 ^ 20000) init = some d :=
  long_run (10 ^ 20000) 130000000 (by native_decide)

#print axioms no_halt_far

end H68492.Long
