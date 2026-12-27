import LongGame

/-!
# Start C: no halt in 10^10 steps, and the one event does not come in 4·10^9 trip rules

This start is the holdout 1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---.
Evaluated by `native_decide` with compiled code loaded: `check_big.sh`, about 5 minutes.
-/

namespace H156554

theorem longC : (∃ d, steps longN (TM.blankCfg .C) = some d) ∧
    ∀ m, m < rulesN → ∃ t, nexts m startC = some t ∧ ¬ t.Meets :=
  long_of from_C (by native_decide : longOk startC = true)

#print axioms longC

end H156554
