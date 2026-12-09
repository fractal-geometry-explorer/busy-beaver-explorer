import Machine

/-!
# 1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF: a halting seed made of the gas's own defects

The 40-cell segment `0010101010100001010101010110101010011001` with the head in state B on cell 34 (counted from 0 at the left) halts after
167 steps, whatever the tape outside the segment. It is the mirror image of the seed of 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA: the head, moving right, turns at the pair `1100` leaving `000`, bounces among the defects to its left and comes back to the `000` in phase B. Every defect in it occurs in the run, so no rule about single
defects can exclude a halt: what has kept the run from halting so far is which arrangements of defects occur.
Found by `tools/defectgas/typeb.py`; the proof is `rfl` (kernel).
-/

namespace H51276
open TM

set_option maxRecDepth 100000 in
/-- The halting seed: from this segment, with any tape around it, the machine halts after 167 steps. -/
theorem halting_seed (L R : Tape) :
    steps 167 ⟨app [false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, true, false, false] L, app [false, true, true, false, false, true] R, .B⟩ =
      some ⟨app [true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true] L, app [true] R, .E⟩ ∧
    step ⟨app [true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true] L, app [true] R, .E⟩ = none := ⟨rfl, rfl⟩

end H51276
