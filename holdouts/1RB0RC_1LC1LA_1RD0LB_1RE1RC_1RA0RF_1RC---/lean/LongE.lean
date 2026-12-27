import LongGame

/-!
# Start E: no halt in 10^10 steps, and the one event does not come in 4·10^9 trip rules

This start is the holdout 1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---.
Evaluated by `native_decide` with compiled code loaded: `check_big.sh`, about 5 minutes.
-/

namespace H156554

theorem longE : (∃ d, steps longN (TM.blankCfg .E) = some d) ∧
    ∀ m, m < rulesN → ∃ t, nexts m startE = some t ∧ ¬ t.Meets :=
  long_of from_E (by native_decide : longOk startE = true)

#print axioms longE

end H156554
