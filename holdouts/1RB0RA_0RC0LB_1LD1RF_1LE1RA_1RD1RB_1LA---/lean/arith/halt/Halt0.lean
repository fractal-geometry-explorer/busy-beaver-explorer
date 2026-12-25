import Arith.Whole
import Arith.Pstep
import Reach

/-! # `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` halts from blank tape -/

namespace H97509
open TM

/-- the computation, compiled: 1929 rounds, then moves until 730 exact blocks are left, then the reader -/
theorem check0 : check 1900 20 880 1929 730 start0 = true := by native_decide

/-- **From the first round start, rounds lead to a fatal block.** -/
theorem fatal0 : ∃ t, Rounds start0 t ∧ Fatal t := check_sound pstep_sound good0 check0

/-- **`1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` halts from blank tape.** -/
theorem blank_halts0 : Halts H97509.trans (blankCfg .A) := by
  obtain ⟨t, h, hf⟩ := fatal0
  exact halt0 h hf

#print axioms blank_halts0

end H97509
