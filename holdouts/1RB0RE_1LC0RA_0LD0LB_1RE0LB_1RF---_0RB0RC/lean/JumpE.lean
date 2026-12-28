import Jump

/-!
# 1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA: no halt in the first 10^50,000,000 steps

2,000 rounds of the proved walk one by one, then jumps (`Jump.lean`) until the number of the tail has 25 million decimal digits, by
`native_decide` with compiled code (`check_jump.sh`, about 6 minutes).
-/

namespace H98520.Jump

open TM

theorem blank_runs_jump1 : ∃ c, TM.steps sib1 (10 ^ 50000000) (blankCfg .A) = some c :=
  far_sound1 (e := 25000000) (B := 83048203) (m := 2000) (f := 10000) (by decide) (by native_decide)

end H98520.Jump

#print axioms H98520.Jump.blank_runs_jump1
