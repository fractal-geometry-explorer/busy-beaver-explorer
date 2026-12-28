import TM.CarryRun
import TM.FlatRun
import TM.Memo
import TM.SharedTape
import TM.SymRun
import TM.ChunkRun

/-!
# No halt in the first `10^e` steps, for many machines

`NoHalt m e` is about the machine written as text. The run is `far` of `TM/CarryRun.lean`: blocks of `K` cells, one block carried behind
the head, equal blocks crossed in one move. For machines with counters inside counters it is `reach` of `TM/Memo.lean`: the tape is a
tree of blocks of `B` cells, and what the head does in a part of the tape it has met before is looked up (rounds of about `cap` moves).
For machines whose long runs repeat a pattern it is `far` of `TM/SymRun.lean`: blocks of `K` cells again, but with the lengths of long
runs as unknowns, so that a pattern is followed once and then taken as often as it fits (so many calls of the outermost loop; `true`:
left and right exchanged).
For machines with an irregular tape it is `far` of `TM/FlatRun.lean`: blocks of 12 cells in an array of `size` blocks,
changed in place. For machines on whose tapes nothing repeats it is `reach` of `TM/ChunkRun.lean`: chunks of 16 cells, each
crossed by one look at a table.
For machines that pass over tape that they hardly change it is `reach` of `TM/SharedTape.lean`: blocks of `K` cells at fixed places, joined
in pairs, pairs of pairs and so on, where every crossing of such a stretch of tape is remembered.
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

def reachesSym (m : String) (K : Nat) (mirrored : Bool) (rounds e : Nat) : Bool :=
  if mirrored then Sym.far (Sym.mir (CarryRun.ofText m)) K (10 ^ e) rounds else Sym.far (CarryRun.ofText m) K (10 ^ e) rounds

theorem no_halt_sym {m : String} {e : Nat} (K : Nat) (mirrored : Bool) (rounds : Nat) (h : reachesSym m K mirrored rounds e = true) :
    NoHalt m e := by
  unfold reachesSym at h
  split at h
  · exact Sym.far_mir_ok h
  · exact Sym.far_ok h

def reachesFlat (m : String) (size e : Nat) : Bool := FlatRun.far (CarryRun.ofText m) size (10 ^ e) (10 ^ e)

theorem no_halt_flat {m : String} {e : Nat} (size : Nat) (h : reachesFlat m size e = true) : NoHalt m e := FlatRun.far_ok h

def reachesChunk (m : String) (e : Nat) : Bool := decide (10 ^ e ≤ Chunk.reach (CarryRun.ofText m) (10 ^ e))

theorem no_halt_chunk {m : String} {e : Nat} (h : reachesChunk m e = true) : NoHalt m e :=
  Chunk.reach_ok _ (of_decide_eq_true h)

def reachesShared (m : String) (K e : Nat) : Bool := decide (10 ^ e ≤ SharedTape.reach (CarryRun.ofText m) K (Fin.ofNat 6) {} 0 (10 ^ e) (10 ^ 12))

theorem no_halt_shared {m : String} {e : Nat} (K : Nat) (h : reachesShared m K e = true) : NoHalt m e :=
  SharedTape.run_ok (dec := Fin.ofNat 6) {} 0 (10 ^ e) (10 ^ 12) (by decide) (of_decide_eq_true h)

end Far
