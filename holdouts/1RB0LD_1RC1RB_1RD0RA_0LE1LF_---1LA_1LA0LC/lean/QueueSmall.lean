import QueueProof

/-! # A run of 10⁹ steps with the queue program, without loaded compiled code -/

namespace H21414

theorem no_halt_e9 : ∃ c, steps (10 ^ 9) (TM.blankCfg .A) = some c :=
  check_spec (fuel := 1000000000) (by native_decide)

#print axioms no_halt_e9

end H21414
