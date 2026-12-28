import Partners

/-!
# The mirror machine: 10^1000 steps from blank tape without a halt

As `Long.lean`, with the same table started in state `C`.
-/

namespace H180438

open TM

/-- `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` -/
theorem mirror_runs_1e1000 : ∃ c, TM.steps transM (10 ^ 1000) (blankCfg .A) = some c :=
  mirror_long (by native_decide : long .C (10 ^ 1000) = true)
#print axioms mirror_runs_1e1000

end H180438
