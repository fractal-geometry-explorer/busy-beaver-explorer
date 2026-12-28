import LongRun

/-! # A long run without a halt

`check` starts the fast program after a million steps, as soon as F stands 100 pairs from the right end, and lets it make 10⁴¹ steps
(about six minutes and 3 GB of memory with `check_long.sh`). -/

namespace H147101

/-- **No halt in the first 10⁴¹ steps** from blank tape. -/
theorem no_halt_far : ∃ c, steps (10 ^ 41) (TM.blankCfg .A) = some c :=
  check_spec (n0 := 1000000) (fuel := 10000000) (laps := 100000) (by native_decide)

#print axioms no_halt_far

end H147101
