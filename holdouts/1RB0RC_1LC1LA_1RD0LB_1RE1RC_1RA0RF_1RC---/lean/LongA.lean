import LongGame

/-!
# Start A: no halt in 10^10 steps, and the one event does not come in 4·10^9 trip rules

This start is the holdout 1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC--- itself.
Evaluated by `native_decide` with compiled code loaded: `check_big.sh`, about 5 minutes.
-/

namespace H156554

theorem longA : (∃ d, steps longN (TM.blankCfg .A) = some d) ∧
    ∀ m, m < rulesN → ∃ t, nexts m startA = some t ∧ ¬ t.Meets :=
  long_of from_A (by native_decide : longOk startA = true)

#print axioms longA

end H156554
