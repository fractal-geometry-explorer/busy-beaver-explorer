import Machine
import TM.RightMemo

/-!
# 1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE: a run that remembers the left part of the tape

A trip through the left part of the tape leaves it as it was, 5 cells further out.  `TM/RightMemo.lean` crosses such a part
in one move once it has seen one trip through it, here for the mirrored table.
-/

namespace H64598

open TM

/-- Does the run of `f` moves reach step `n`? -/
def far (f n : Nat) : Bool := decide (n ≤ RightMemo.reach (RightMemo.mir trans) .A 5 f)

theorem runs_of_far {f n : Nat} (h : far f n = true) : ∃ c, steps n init = some c :=
  RightMemo.run_ok_mir (δ := trans) .A 5 f n (of_decide_eq_true h)

end H64598
