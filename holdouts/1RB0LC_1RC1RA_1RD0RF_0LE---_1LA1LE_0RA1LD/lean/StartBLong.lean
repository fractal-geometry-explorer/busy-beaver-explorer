import Starts

/-! The run of `Starts.lean` from state B for 10^15 steps, checked by `check_long.sh`. -/

namespace H126068

theorem startB_runs_long : ∃ c, TM.steps startB 1000000000000000 (TM.blankCfg .A) = some c :=
  startB_runs (n := 1000000000000000) (by native_decide)

end H126068

#print axioms H126068.startB_runs_long
