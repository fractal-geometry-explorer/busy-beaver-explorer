import QueueProof

/-! # A long run without a halt

The queue program makes 10¹⁵ steps, about 8 million trips from one end of the tape to the other (`check_long.sh`, compiled code). -/

namespace H21414

/-- **No halt in the first 10¹⁵ steps** from blank tape. -/
theorem no_halt_far : ∃ c, steps (10 ^ 15) (TM.blankCfg .A) = some c :=
  check_spec (fuel := 1000000000) (by native_decide)

#print axioms no_halt_far

end H21414
