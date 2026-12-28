import Long

/-! # No halt in the first 10^30 steps

`native_decide` with compiled code loaded (`check_long.sh`), about 20 minutes.  The program is `check` of `TableRun.lean`; `long_run`
of `Long.lean` says what its answer means. -/

namespace H36703

open TM

/-- **1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC does not halt in its first 10^30 steps from blank tape.** -/
theorem blank_runs_long : ∃ d, steps (10 ^ 30) init = some d :=
  long_run (n := 291058) (c := 0) (w := wallA) (f := 10 ^ 8) (m := 10000) (k := 10 ^ 6)
    (by native_decide) (by native_decide) (by native_decide)

end H36703

#print axioms H36703.blank_runs_long
