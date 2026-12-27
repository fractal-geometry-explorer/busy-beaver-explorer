import Gap
import Front

/-!
# Any row behind the gap

Hand-written (the four words are computed by running the machine).  The counter in the gap meets an untouched row of pairs b1 whose
free cells b lie on its grid.  Whatever the row is, the head reaches its first cell in state C and runs over all of it (`cross_any`),
for every length of the gap, as long as the left part answers the packets needed.
-/

namespace H60438

open TM

set_option maxRecDepth 20000

/-- What stands left of the head at its first contact with the row, 0 cells after the last whole step. -/
def any0 : List Bool :=
  [true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true]

theorem meet_any0 (L R : Tape) :
    steps 121 ⟨app uL L, app YT (gap 0 R), .D⟩ = some ⟨app any0 L, R, .C⟩ := rfl

/-- What stands left of the head at its first contact with the row, 1 cells after the last whole step. -/
def any1 : List Bool :=
  [true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true]

theorem meet_any1 (L R : Tape) :
    steps 123 ⟨app uL L, app YT (gap 1 (cons true R)), .D⟩ = some ⟨app any1 L, R, .C⟩ := rfl

/-- What stands left of the head at its first contact with the row, 2 cells after the last whole step. -/
def any2 : List Bool :=
  [true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true]

theorem meet_any2 (L R : Tape) :
    steps 137 ⟨app uL L, app YT (gap 2 R), .D⟩ = some ⟨app any2 L, R, .C⟩ := rfl

/-- What stands left of the head at its first contact with the row, 3 cells after the last whole step. -/
def any3 : List Bool :=
  [true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true]

theorem meet_any3 (L R : Tape) :
    steps 139 ⟨app uL L, app YT (gap 3 (cons true R)), .D⟩ = some ⟨app any3 L, R, .C⟩ := rfl

/-- The row after the head has run over it, left of the head: every pair b1 has become (not b)1. -/
def flipped (bs : List Bool) (L : Tape) : Tape := bs.foldl (fun l b => cons true (cons (!b) l)) L

theorem then_cross {k : Nat} {c : Config} {L R : Tape} (bs : List Bool) (h : steps k c = some ⟨L, grid bs R, .C⟩) :
    ∃ s, steps s c = some ⟨flipped bs L, R, .C⟩ := ⟨_, steps_seq trans h (cross_grid bs L R)⟩

/-- **The head runs over any row on its grid**, for every gap 4 n + r: every row bs, everything (R) right of it.  For r = 1 and 3 the
row begins with the 1 of a pair. -/
theorem cross_any (n : Nat) (L L1 L' : Tape) (ha : Ans n L L1) (hl : Answer L1 L') (bs : List Bool) (R : Tape) :
    (∃ s, steps s ⟨L, app pk (app YT (gap (4 * n + 0) (grid bs R))), .E⟩ = some ⟨flipped bs (app any0 L'), R, .C⟩) ∧
    (∃ s, steps s ⟨L, app pk (app YT (gap (4 * n + 1) (cons true (grid bs R)))), .E⟩ = some ⟨flipped bs (app any1 L'), R, .C⟩) ∧
    (∃ s, steps s ⟨L, app pk (app YT (gap (4 * n + 2) (grid bs R))), .E⟩ = some ⟨flipped bs (app any2 L'), R, .C⟩) ∧
    (∃ s, steps s ⟨L, app pk (app YT (gap (4 * n + 3) (cons true (grid bs R)))), .E⟩ = some ⟨flipped bs (app any3 L'), R, .C⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨s, h⟩ := gap_meet n 0 L L1 L' _ _ _ ha hl ⟨_, meet_any0 L' (grid bs R)⟩; exact then_cross bs h
  · obtain ⟨s, h⟩ := gap_meet n 1 L L1 L' _ _ _ ha hl ⟨_, meet_any1 L' (grid bs R)⟩; exact then_cross bs h
  · obtain ⟨s, h⟩ := gap_meet n 2 L L1 L' _ _ _ ha hl ⟨_, meet_any2 L' (grid bs R)⟩; exact then_cross bs h
  · obtain ⟨s, h⟩ := gap_meet n 3 L L1 L' _ _ _ ha hl ⟨_, meet_any3 L' (grid bs R)⟩; exact then_cross bs h

end H60438

#print axioms H60438.cross_any
