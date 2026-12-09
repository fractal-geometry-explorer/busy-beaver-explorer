import Machine
import Seq

/-! # The tape as a list of chunks

A sweep starts with the head at the left end of the tape in state C.  The tape there is a list of *chunks*: a word
`w` followed by `n` copies of `a = 001`.  The first chunk's word is the *lead* (empty, or `1010` right after a
carry ran into the end); the last chunk usually has no copies (its word is the end of the tape). -/

namespace H175626
open TM

/-- A chunk: a word and the number of copies of `a = 001` after it. -/
abbrev Chunk := List Bool × Nat

/-- The word `a = 001`. -/
def A : List Bool := [false, false, true]

/-- The chunks in front of the tape `R`. -/
def blk : List Chunk → Tape → Tape
  | [], R => R
  | (w, n) :: cs, R => app w (rep n A (blk cs R))

theorem blk_append (xs ys : List Chunk) (R : Tape) : blk (xs ++ ys) R = blk xs (blk ys R) := by
  induction xs with
  | nil => rfl
  | cons c xs ih => obtain ⟨w, n⟩ := c; simp only [List.cons_append, blk, ih]

/-- The configuration at the start of a sweep: head at the left end in state C. -/
def tape (cs : List Chunk) : Config := ⟨blank, blk cs blank, .C⟩

/-- A list of blocks `f t` written with `sq` is a list of chunks, when each block is. -/
theorem blk_flatMap {α : Type} (enc : α → List Chunk) (f : α → Tape → Tape)
    (h : ∀ t X, blk (enc t) X = f t X) (ts : List α) (rest : List Chunk) (R : Tape) :
    blk (ts.flatMap enc ++ rest) R = sq f ts (blk rest R) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons, List.append_assoc, blk_append, ih, h, sq]

end H175626
