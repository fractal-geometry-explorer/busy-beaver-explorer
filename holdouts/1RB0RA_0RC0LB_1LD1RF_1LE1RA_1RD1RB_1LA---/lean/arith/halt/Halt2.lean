import Arith.Final
import Reach

/-! # `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` halts from blank tape

The same table as in `Halt0.lean`, started in state D (`trans2`, `SameTable.lean`). -/

namespace H97509
open TM

/-- the computation: numbers of 408,503,000 bits, about ten minutes on 4 cores and 8 GB -/
theorem check2_true : check2 [605, 607, 272334757, 272334759, 272334775, 272334777, 272334779, 272335086] 400 200 100 408503100 408503000 = true := by
  native_decide

/-- **From the first round start, rounds lead to a first block that halts the machine.** -/
theorem dead2 : ∃ t, Rounds start2 t ∧ (Fatal t ∨ ExactHalt t) := check2_sound check2_true

/-- **`1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` halts from blank tape.** -/
theorem blank_halts2 : Halts trans2 (blankCfg .A) := by
  obtain ⟨t, h, hf⟩ := dead2
  exact mir_halts_back ren2_ok _ (mir_blank ren2 .A ▸ halts_before reach2 (halts_of_rounds' good2 h hf))

#print axioms blank_halts2

end H97509
