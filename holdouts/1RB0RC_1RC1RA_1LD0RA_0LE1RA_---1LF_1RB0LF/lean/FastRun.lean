import Fast

/-!
# No halt in 10^5000 steps, for both machines with this table

By the proved simulator of `Fast.lean`, evaluated with compiled code (`check_fast.sh`).
-/

namespace H21851

open TM

/-- **`1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF` does not halt in the first 10^5000 steps from blank tape.** -/
theorem run_big : ∃ c, steps (10 ^ 5000) init = some c :=
  from_blank start_reached (by native_decide : 10 ^ 5000 ≤ longA)

/-- **`1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF` does not halt in the first 10^5000 steps from blank tape.** -/
theorem run_big_twin : ∃ c, TM.steps transT (10 ^ 5000) (TM.blankCfg .A) = some c :=
  runT (from_blank startB_reached (by native_decide : 10 ^ 5000 ≤ longT))

end H21851

#print axioms H21851.run_big
#print axioms H21851.run_big_twin
