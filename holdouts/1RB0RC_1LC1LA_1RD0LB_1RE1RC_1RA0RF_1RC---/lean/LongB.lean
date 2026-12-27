import LongGame

/-!
# Start B: no halt in 10^10 steps, and the one event does not come in 4·10^9 trip rules

This start is the holdout 1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---.
Evaluated by `native_decide` with compiled code loaded: `check_big.sh`, about 5 minutes.
-/

namespace H156554

theorem longB : (∃ d, steps longN (TM.blankCfg .B) = some d) ∧
    ∀ m, m < rulesN → ∃ t, nexts m startB = some t ∧ ¬ t.Meets :=
  long_of from_B (by native_decide : longOk startB = true)

#print axioms longB

end H156554
