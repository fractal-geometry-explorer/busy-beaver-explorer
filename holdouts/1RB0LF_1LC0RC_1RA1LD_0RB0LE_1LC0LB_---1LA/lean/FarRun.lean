import Fast

/-!
The run of `Fast.lean`, evaluated by compiled code (`native_decide`; check it with `check_big.sh`).
-/

namespace H153488

/-- No halt in the first 10^1000 steps from blank tape (24,000 overflows). -/
theorem no_halt_1e1000 : ∃ c, steps (10 ^ 1000) init = some c := runs_laps 1000000 24000 _ (by native_decide)

#print axioms no_halt_1e1000

end H153488
