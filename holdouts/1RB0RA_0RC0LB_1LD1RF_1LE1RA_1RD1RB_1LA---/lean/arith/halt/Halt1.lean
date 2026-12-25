import Arith.Whole
import Arith.Pstep
import Reach

/-! # `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` halts from blank tape

The same table as in `Halt0.lean`, started in another state (`trans1`, `SameTable.lean`). -/

namespace H97509
open TM

/-- the computation, compiled (2 to 3 minutes): 26037 rounds, then moves until 8700 exact blocks are left, then the reader -/
theorem check1 : check 26000 20 12960 26037 8700 start1 = true := by native_decide

/-- **From the first round start, rounds lead to a fatal block.** -/
theorem fatal1 : ∃ t, Rounds start1 t ∧ Fatal t := check_sound pstep_sound good1 check1

/-- **`1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` halts from blank tape.** -/
theorem blank_halts1 : Halts trans1 (blankCfg .A) := by
  obtain ⟨t, h, hf⟩ := fatal1
  exact halt1 h hf

#print axioms blank_halts1

end H97509
