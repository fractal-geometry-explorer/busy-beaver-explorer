import Seq

/-! # Re-cutting a list of blocks

A list of blocks `A t ∘ B` (a part `A t` with the block's own parameter, then a fixed part `B`) is, read with the cut
moved, the first part `A t₀`, then blocks `B ∘ A t` for the rest of the list, then `B` once more at the far end.
This is what a sweep does to the bookkeeping when the run boundaries drift by a few cells against the blocks.
Kernel only. -/

namespace H23160
open TM

theorem sq_shift {α : Type} (A : α → Tape → Tape) (B : Tape → Tape) :
    ∀ (ts : List α) (X : Tape),
      B (sq (fun a Y => A a (B Y)) ts X) = sq (fun a Y => B (A a Y)) ts (B X)
  | [], _ => rfl
  | t :: ts, X => by
      show B (A t (B (sq (fun a Y => A a (B Y)) ts X))) = B (A t (sq (fun a Y => B (A a Y)) ts (B X)))
      rw [sq_shift A B ts X]

/-- The re-cut: the blocks `A t (B ·)` for `t :: ts` are `A t` followed by the blocks `B (A a ·)` for `ts`,
followed by `B` in front of the rest of the tape. -/
theorem sq_recut {α : Type} (A : α → Tape → Tape) (B : Tape → Tape) (t : α) (ts : List α) (X : Tape) :
    sq (fun a Y => A a (B Y)) (t :: ts) X = A t (sq (fun a Y => B (A a Y)) ts (B X)) := by
  show A t (B (sq (fun a Y => A a (B Y)) ts X)) = _
  rw [sq_shift A B ts X]

/-- The same for a list written last element first (`sqr`): blocks `A t (B ·)` for `ts ++ [t]`. -/
theorem sqr_recut {α : Type} (A : α → Tape → Tape) (B : Tape → Tape) (t : α) (ts : List α) (X : Tape) :
    sqr (fun a Y => A a (B Y)) (ts ++ [t]) X = A t (sqr (fun a Y => B (A a Y)) ts (B X)) := by
  rw [sqr_eq, sqr_eq, List.reverse_append]
  exact sq_recut A B t ts.reverse X

end H23160
