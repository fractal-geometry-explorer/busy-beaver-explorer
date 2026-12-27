import TM.CarryRun

/-!
# No halt in the first `10^e` steps, for many machines

`NoHalt m e` is about the machine written as text. The run is `far` of `TM/CarryRun.lean`: blocks of `K` cells, one block carried behind
the head, equal blocks crossed in one move. `Runs.lean` has one theorem for each machine.
-/

namespace Far

open TM

/-- The machine `m`, started in state A on blank tape, makes `10^e` steps without halting. -/
def NoHalt (m : String) (e : Nat) : Prop := ∃ c, steps (CarryRun.ofText m) (10 ^ e) (blankCfg 0) = some c

def reaches (m : String) (K e : Nat) : Bool := CarryRun.far (CarryRun.ofText m) K 0 (10 ^ e) (10 ^ 12)

theorem no_halt {m : String} {e : Nat} (K : Nat) (h : reaches m K e = true) : NoHalt m e := CarryRun.far_ok h

end Far
