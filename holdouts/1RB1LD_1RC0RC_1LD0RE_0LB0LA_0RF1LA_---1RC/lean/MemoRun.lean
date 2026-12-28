import Machine
import TM.RightMemo

/-!
# 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC: a run that remembers the right part of the tape

A trip through the right part of the tape leaves it as it was, 2 cells further out.  `TM/RightMemo.lean` crosses such a part
in one move once it has seen one trip through it.
-/

namespace H106785

open TM

/-- Does the run of `f` moves reach step `n`? -/
def far (f n : Nat) : Bool := decide (n ≤ RightMemo.reach trans .A 2 f)

theorem runs_of_far {f n : Nat} (h : far f n = true) : ∃ c, steps n init = some c :=
  RightMemo.run_ok (δ := trans) .A 2 f n (of_decide_eq_true h)

end H106785
