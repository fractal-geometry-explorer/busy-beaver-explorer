import QueueRun

/-! # A long run without a halt

`check` starts the queue program at the 201st visit of the left end and lets it make 10²² steps, about 2.6·10⁸ visits (about six minutes
with `check_long.sh`). -/

namespace H41852

/-- **No halt in the first 10²² steps** from blank tape. -/
theorem no_halt_far : ∃ c, steps (10 ^ 22) (TM.blankCfg .A) = some c :=
  check_spec (v := 200) (fuel := 1000000000) (by native_decide)

#print axioms no_halt_far

end H41852
