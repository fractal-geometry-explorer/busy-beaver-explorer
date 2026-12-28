import FoldMany

/-!
# No halt in the first 10^17 steps

The fast run (`Fold.lean`, proved in `FoldMany.lean`), by compiled code: about 1.4 * 10^8 round trips.  Checked by
`check_fold.sh`, which loads the compiled code; without that it would take far longer.
-/

namespace H174142

open TM Fold

/-- **No halt in the first 10^17 steps from blank tape.** -/
theorem runs_1e17 : ∃ c, steps 100000000000000000 init = some c :=
  no_halt_of_go (n := 3005323) (f := 1000000) (L := L0) (w := w0) (R := R0) (by native_decide) (by native_decide)

#print axioms runs_1e17

end H174142
