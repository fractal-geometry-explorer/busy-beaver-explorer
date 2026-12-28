import Machine
import TM.ReturnParts
import TM.SameTable

/-!
# 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB: the halt, reduced to a count of returns

Mirrored and with its states renamed, this machine is the table of `TM/ReturnSym.lean` started in state F.
`halts_of_returns`: if the evaluator of `TM/ReturnWords.lean` finds the halt after `n` returns, the machine halts from
blank tape.  Kernel only; the run itself is checked in parts (`halt/`).
-/

namespace H29825

open TM

/-- The states of the table in `TM/ReturnSym.lean`, in this machine. -/
def name : ReturnWalk.St → St
  | .F => .A | .A => .B | .B => .C | .C => .D | .D => .E | .E => .F

theorem halts_iff : HaltsFromBlank ↔ Halts ReturnWalk.tm (blankCfg .F) :=
  halts_mirror ReturnWalk.tm trans name (fun q b => by cases q <;> cases b <;> rfl) .F

theorem halts_of_returns {f n : Nat} (h : ReturnWalk.check f n ReturnWalk.seedF = true) : HaltsFromBlank :=
  halts_iff.2 (ReturnWalk.halts_F h)

/-- The same, with the run in parts: `a` is the word after `n` returns. -/
theorem halts_of_last_part {f n m : Nat} {a : ReturnWalk.Word} (h : ReturnWalk.After ReturnWalk.seedF n a)
    (k : ReturnWalk.check f m a = true) : HaltsFromBlank :=
  halts_iff.2 (ReturnWalk.boot_F.halts (ReturnWalk.halts_of_parts h k))

end H29825
