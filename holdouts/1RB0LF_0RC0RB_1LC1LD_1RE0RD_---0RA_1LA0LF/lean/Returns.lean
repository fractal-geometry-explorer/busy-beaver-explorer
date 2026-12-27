import Machine
import TM.ReturnParts
import TM.SameTable

/-!
# 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF: the halt, reduced to a count of returns

This machine is the table of `TM/ReturnSym.lean`.  `halts_of_returns`: if the evaluator of `TM/ReturnWords.lean` finds
the halt after `n` returns of the head to the left wall, the machine halts from blank tape.  Kernel only; the
evaluation is in `HaltLong.lean`.
-/

namespace H147837

open TM

/-- The states of the table in `TM/ReturnSym.lean`, in this machine. -/
def name : ReturnWalk.St → St
  | .A => .A | .B => .B | .C => .C | .D => .D | .E => .E | .F => .F

theorem halts_of_returns {f n : Nat} (h : ReturnWalk.check f n ReturnWalk.seedA = true) : HaltsFromBlank :=
  (halts_rename ReturnWalk.tm trans name (fun q b => by cases q <;> cases b <;> rfl) .A).2 (ReturnWalk.halts_A h)

end H147837
