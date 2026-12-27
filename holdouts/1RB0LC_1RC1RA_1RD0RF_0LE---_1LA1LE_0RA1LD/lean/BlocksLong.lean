import Blocks

/-! The run of `Blocks.lean` for 10^15 steps, checked by `check_long.sh`. -/

namespace H126068

theorem blank_runs_long : ∃ c, steps 1000000000000000 init = some c :=
  blank_runs (n := 1000000000000000) (by native_decide)

end H126068

#print axioms H126068.blank_runs_long
