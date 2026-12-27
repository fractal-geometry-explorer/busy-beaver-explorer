import TM.CarryRun
import TM.Memo

/-!
# No halt in the first `10^e` steps, for many machines

`NoHalt m e` is about the machine written as text. The run is `far` of `TM/CarryRun.lean`: blocks of `K` cells, one block carried behind
the head, equal blocks crossed in one move. For machines with counters inside counters it is `reach` of `TM/Memo.lean`: the tape is a
tree of blocks of `B` cells, and what the head does in a part of the tape it has met before is looked up (rounds of about `cap` moves).
`Runs.lean` has one theorem for each machine.
-/

namespace Far

open TM

/-- The machine `m`, started in state A on blank tape, makes `10^e` steps without halting. -/
def NoHalt (m : String) (e : Nat) : Prop := ∃ c, steps (CarryRun.ofText m) (10 ^ e) (blankCfg 0) = some c

def reaches (m : String) (K e : Nat) : Bool := CarryRun.far (CarryRun.ofText m) K 0 (10 ^ e) (10 ^ 12)

theorem no_halt {m : String} {e : Nat} (K : Nat) (h : reaches m K e = true) : NoHalt m e := CarryRun.far_ok h

def reachesTree (m : String) (B cap e : Nat) : Bool := decide (10 ^ e ≤ Memo.reach (CarryRun.ofText m) 0 B (10 ^ e) cap (15 * 10 ^ 7))

theorem no_halt_tree {m : String} {e : Nat} (B cap : Nat) (h : reachesTree m B cap e = true) : NoHalt m e :=
  Memo.run_ok _ 0 B (10 ^ e) cap (15 * 10 ^ 7) (of_decide_eq_true h)

end Far
