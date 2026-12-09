import Machine

/-!
# 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB: a halting seed made of the gas's own defects

The 36-cell segment `010101010101001001010110101010101010` with the head in state B on cell 3 (counted from 0 at the left) halts after
39 steps, whatever the tape outside the segment. The head, moving right, crosses `00100` and turns at `11`; on its way back it turns again inside the rewritten `00100`, which leaves `1100` behind it with the head on its right; it bounces off the `11` once more and comes back moving left in state C, which halts at `1100`. The words `00100` and `11` both occur in the run. Every defect in it occurs in the run, so no rule about single
defects can exclude a halt: what has kept the run from halting so far is which arrangements of defects occur.
Found by `tools/defectgas/typeb.py`; the proof is `rfl` (kernel).
-/

namespace H138104
open TM

set_option maxRecDepth 100000 in
/-- The halting seed: from this segment, with any tape around it, the machine halts after 39 steps. -/
theorem halting_seed (L R : Tape) :
    steps 39 ⟨app [false, true, false] L, app [true, false, true, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false] R, .B⟩ =
      some ⟨app [false, true, false, true, false, true, false, true, false, false, true, false] L, app [true, false, false, true, false, true, true, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false] R, .E⟩ ∧
    step ⟨app [false, true, false, true, false, true, false, true, false, false, true, false] L, app [true, false, false, true, false, true, true, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false] R, .E⟩ = none := ⟨rfl, rfl⟩

end H138104
