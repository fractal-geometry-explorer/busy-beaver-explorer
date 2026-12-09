import Machine

/-!
# 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA: a halting seed made of the gas's own defects

The 40-cell segment `1001100101010110101010101000010101010100` with the head in state D on cell 5 (counted from 0 at the left) halts after
165 steps, whatever the tape outside the segment. The head, moving left, has just reached the pair `0011` in the phase that turns back: it turns, leaving `000`, bounces among the defects to its right (`11`, `0000`), and comes back to the `000` in phase D. Every defect in it occurs in the run, so no rule about single
defects can exclude a halt: what has kept the run from halting so far is which arrangements of defects occur.
Found by `tools/defectgas/typeb.py`; the proof is `rfl` (kernel).
-/

namespace H144929
open TM

set_option maxRecDepth 100000 in
/-- The halting seed: from this segment, with any tape around it, the machine halts after 165 steps. -/
theorem halting_seed (L R : Tape) :
    steps 165 ⟨app [true, true, false, false, true] L, app [false, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, true, false, false] R, .D⟩ =
      some ⟨app [] L, app [true, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true] R, .A⟩ ∧
    step ⟨app [] L, app [true, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true] R, .A⟩ = none := ⟨rfl, rfl⟩

end H144929
