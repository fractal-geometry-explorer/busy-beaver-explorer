import Machine

/-!
# 1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA: from fives to elevens

Rolled-up pairs of five-blocks become blocks of eleven once `front` is to the right of the head, whatever
lies further to the left and to the right. That a run always gets to `front` is not proved here.
-/

namespace H176216

open TM

/-- The cell under the head and the 55 cells to its right: 1 0 1^5 0 1^11 0 1^9 0 1^5 0 1^9 0 1^5 0 1^4. -/
abbrev front : List Bool :=
  [true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true]

/-- One unit `110111010110` of rolled-up fives, nearest cell first. -/
abbrev unit : List Bool := [false, true, true, false, true, false, true, true, true, false, true, true]

/-- The 12 cells that a unit leaves behind `front`. -/
abbrev eleven : List Bool := [true, true, true, false, true, true, true, true, true, true, true, true]

set_option maxRecDepth 4000 in
/-- 346 steps turn one unit into 12 cells behind `front`, for all tapes `L` and `R`. -/
theorem eleven_one (L R : Tape) :
    steps 346 ⟨app unit L, app front R, .A⟩ = some ⟨L, app front (app eleven R), .A⟩ := rfl

/-- The same for `a` units in a row. -/
theorem eleven_many (a : Nat) (L R : Tape) :
    steps (a * 346) ⟨rep a unit L, app front R, .A⟩ = some ⟨L, app front (rep a eleven R), .A⟩ :=
  cross_l trans eleven_one a L R

end H176216
