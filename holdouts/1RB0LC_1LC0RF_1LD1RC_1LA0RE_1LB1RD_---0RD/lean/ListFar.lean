import Far

/-!
# No halt in the first 10^12 steps

The list program with its exact step count (`Far.lean`), run for 2,240,000 stops by compiled code.  Checked by
`check_far.sh`, which loads the compiled code of `Far.lean`; without that it would take hours.
-/

namespace H174142

open TM

/-- **No halt in the first 10^12 steps from blank tape.** -/
theorem runs_1e12 : ∃ c, steps 1000000000000 init = some c := no_halt_of_far (n := 2240000) (by native_decide)

#print axioms runs_1e12

end H174142
