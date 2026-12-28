import Starts

/-! The run of `Starts.lean` from state E for 2.5·10^13 steps (from there on the head spends a very long time inside the tape, where the shortcuts save little), checked by `check_long.sh`. -/

namespace H126068

theorem startE_runs_long : ∃ c, TM.steps startE 25000000000000 (TM.blankCfg .A) = some c :=
  startE_runs (n := 25000000000000) (by native_decide)

end H126068

#print axioms H126068.startE_runs_long
