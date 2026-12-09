import Machine
import Seq

/-! # The tape as a list of chunks

A sweep starts with the head at the left end of the tape in state D, reading 0.  The tape there is a list of
*chunks*: a word `w` followed by `n` copies of the pair `ba = 111010` (`a = 10`, `b = 1110`).  The first chunk's word
is the *lead* (`0 b` in a normal sweep, and `0 aa`, `0 <5>`, `0`, `0 bb` in the four sweeps after an overflow), the
middle words are the digits `a`, `b`, `ab`, `bb` (0, 1, 2, 3) of the base-4 counter, and the last chunk is the end of
the tape (`E4 = 1111`, `E3 = 111`, `E1 = 1`) with no copies.  A digit may have an empty block after it. -/

namespace H110862
open TM

/-- A chunk: a word and the number of copies of `ba` after it. -/
abbrev Chunk := List Bool × Nat

/-- The pair `ba = 111010`. -/
def BA : List Bool := [true, true, true, false, true, false]

/-- The chunks in front of the tape `R`. -/
def blk : List Chunk → Tape → Tape
  | [], R => R
  | (w, n) :: cs, R => app w (rep n BA (blk cs R))

theorem blk_append (xs ys : List Chunk) (R : Tape) : blk (xs ++ ys) R = blk xs (blk ys R) := by
  induction xs with
  | nil => rfl
  | cons c xs ih => obtain ⟨w, n⟩ := c; simp only [List.cons_append, blk, ih]

/-- The configuration at the start of a sweep: head at the left end in state D. -/
def tape (cs : List Chunk) : Config := ⟨blank, blk cs blank, .D⟩

/-- A list of blocks `f t` written with `sq` is a list of chunks, when each block is. -/
theorem blk_flatMap {α : Type} (enc : α → List Chunk) (f : α → Tape → Tape)
    (h : ∀ t X, blk (enc t) X = f t X) (ts : List α) (rest : List Chunk) (R : Tape) :
    blk (ts.flatMap enc ++ rest) R = sq f ts (blk rest R) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons, List.append_assoc, blk_append, ih, h, sq]

/-- The digits: `a = 10`, `b = 1110`, `ab`, `bb`. -/
def wa : List Bool := [true, false]
def wb : List Bool := [true, true, true, false]
def wab : List Bool := [true, false, true, true, true, false]
def wbb : List Bool := [true, true, true, false, true, true, true, false]

/-- The ends of the tape. -/
def E4 : List Bool := [true, true, true, true]
def E3 : List Bool := [true, true, true]
def E1 : List Bool := [true]

/-- The leads, each with the cell under the head (0) in front: `0 b`, and after an overflow `0 aa`, `0 <5>` (five
ones), `0`, `0 bb`. -/
def Lb : List Bool := [false, true, true, true, false]
def Laa : List Bool := [false, true, false, true, false]
def L5 : List Bool := [false, true, true, true, true, true, false]
def L0 : List Bool := [false]
def Lbb : List Bool := [false, true, true, true, false, true, true, true, false]

end H110862
