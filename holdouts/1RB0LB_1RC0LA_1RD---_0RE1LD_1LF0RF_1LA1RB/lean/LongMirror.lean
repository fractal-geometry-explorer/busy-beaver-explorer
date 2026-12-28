import Mirror

/-!
# The mirror machine: 10^100 steps from blank tape without a halt

As `Long.lean`, with the same table started in state `E`.
-/

namespace H3389

open TM

/-- `1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF` -/
theorem mirror_runs_1e100 : ∃ c, TM.steps transM (10 ^ 100) (blankCfg .A) = some c :=
  mirror_long (by native_decide : long .E (10 ^ 100) = true)
#print axioms mirror_runs_1e100

end H3389
