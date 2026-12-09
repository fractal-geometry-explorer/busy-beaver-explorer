import Machine

/-!
# 1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---: a halting seed made of the gas's own defects

The 40-cell segment `1001100101010110101010101000010101010100` with the head in state C on cell 5 (counted from 0 at the left) halts after
167 steps, whatever the tape outside the segment. It is the seed of 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA, unchanged: the head, moving left, turns at the pair `0011` leaving `000`, bounces among the defects to its right and comes back to the `000` in phase C. Every defect in it occurs in the run, so no rule about single
defects can exclude a halt: what has kept the run from halting so far is which arrangements of defects occur.
Found by `tools/defectgas/typeb.py`; the proof is `rfl` (kernel).
-/

namespace H25733
open TM

set_option maxRecDepth 100000 in
/-- The halting seed: from this segment, with any tape around it, the machine halts after 167 steps. -/
theorem halting_seed (L R : Tape) :
    steps 167 ⟨app [true, true, false, false, true] L, app [false, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, true, false, false] R, .C⟩ =
      some ⟨app [] L, app [true, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true] R, .F⟩ ∧
    step ⟨app [] L, app [true, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true] R, .F⟩ = none := ⟨rfl, rfl⟩

end H25733
