import Partners

/-!
# The third machine: 10^1000 steps from blank tape without a halt

As `Long.lean`, with the same table started in state `D`.
-/

namespace H180438

open TM

/-- `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` -/
theorem partner_runs_1e1000 : ∃ c, TM.steps transS (10 ^ 1000) (blankCfg .A) = some c :=
  partner_long (by native_decide : long .D (10 ^ 1000) = true)
#print axioms partner_runs_1e1000

end H180438
