import ClimbDefs

/-! No halt from blank tape in the first 10^18 steps (about 10^9 climbs of the run of ones). -/

namespace H92364

/-- The run from blank tape goes on for 10^18 steps (`native_decide`). -/
theorem blank_runs_far : ∃ c, steps (10 ^ 18) init = some c :=
  runs (by native_decide)

end H92364
