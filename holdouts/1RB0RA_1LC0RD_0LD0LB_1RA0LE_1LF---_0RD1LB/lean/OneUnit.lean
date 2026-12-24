import Machine

/-!
# 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB: a single unit is a closed system

A unit alone in alternating background, met by the travelling head again and again.  The head comes back on the side
where it left.  From the right it can arrive in one state only (the background fixes it), from the left in two.
Starting from the unit `11100` with the head on its left, exactly 25 pairs (unit, side of the head) occur, and these
are their 39 meetings, each on a window that holds the unit before and everything that is left after.  In each of them
the head leaves again, and every unit that is left, with the side where the head left, is one of the 25 pairs: so a
unit that meets no other unit never halts, whatever the phases in which the head arrives.  Each rule is proved here
by `rfl` (kernel); that the 25 pairs are closed under the rules is read off the table by `units/genunit.py`, which
generated this file.
-/

namespace H138104
open TM

set_option maxRecDepth 100000

/-- Unit `00`, head arriving from the left in state A: after 4 steps it leaves to the left, and `11` is left. -/
theorem unit_00_LA (L R : Tape) :
    steps 4 ⟨app [] L, app [true, false, false, true, false] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, false] R, .B⟩ := rfl

/-- Unit `00`, head arriving from the left in state B: after 4 steps it leaves to the right, and `11` is left. -/
theorem unit_00_LB (L R : Tape) :
    steps 4 ⟨app [] L, app [true, false, false, true, false] R, .B⟩ =
      some ⟨app [false, true, true, false] L, app [false] R, .D⟩ := rfl

/-- Unit `11`, head arriving from the left in state A: after 7 steps it leaves to the left, and `11100` is left. -/
theorem unit_11_LA (L R : Tape) :
    steps 7 ⟨app [false, true, false] L, app [false, true, true, false, true] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, false, true] R, .B⟩ := rfl

/-- Unit `11`, head arriving from the left in state D: after 4 steps it leaves to the right, and `00` is left. -/
theorem unit_11_LD (L R : Tape) :
    steps 4 ⟨app [] L, app [false, true, true, false, true] R, .D⟩ =
      some ⟨app [true, false, false, true] L, app [true] R, .B⟩ := rfl

/-- Unit `111`, head arriving from the left in state A: after 7 steps it leaves to the left, and `111` is left. -/
theorem unit_111_LA (L R : Tape) :
    steps 7 ⟨app [false, true, false] L, app [false, true, true, true, false] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, true, false] R, .B⟩ := rfl

/-- Unit `111`, head arriving from the left in state D: after 5 steps it leaves to the right, and `000` is left. -/
theorem unit_111_LD (L R : Tape) :
    steps 5 ⟨app [] L, app [false, true, true, true, false, true] R, .D⟩ =
      some ⟨app [true, false, false, false, true] L, app [true] R, .B⟩ := rfl

/-- Unit `0000`, head arriving from the left in state A: after 3 steps it leaves to the left, and `00` is left. -/
theorem unit_0000_LA (L R : Tape) :
    steps 3 ⟨app [] L, app [true, false, false, false, false, true] R, .A⟩ =
      some ⟨app [false] L, app [true, true, false, false, true] R, .C⟩ := rfl

/-- Unit `0000`, head arriving from the left in state B: after 7 steps it leaves to the right, and `00` is left. -/
theorem unit_0000_LB (L R : Tape) :
    steps 7 ⟨app [true] L, app [true, false, false, false, false, true] R, .B⟩ =
      some ⟨app [true, false, false, true] L, app [true, false, true] R, .A⟩ := rfl

/-- Unit `11100`, head arriving from the left in state A: after 7 steps it leaves to the left, and `1110100` is left. -/
theorem unit_11100_LA (L R : Tape) :
    steps 7 ⟨app [false, true, false] L, app [false, true, true, true, false, false, true] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, true, false, false, true] R, .B⟩ := rfl

/-- Unit `11100`, head arriving from the left in state D: after 16 steps it leaves to the right, and `1110100` is left. -/
theorem unit_11100_LD (L R : Tape) :
    steps 16 ⟨app [false] L, app [false, true, true, true, false, false, true, false, true] R, .D⟩ =
      some ⟨app [true, false, false, true, false, true, true, true, false] L, app [true] R, .B⟩ := rfl

/-- Unit `1110000`, head arriving from the left in state A: after 7 steps it leaves to the left, and `111010000` is left. -/
theorem unit_1110000_LA (L R : Tape) :
    steps 7 ⟨app [false, true, false] L, app [false, true, true, true, false, false, false, false, true] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, true, false, false, false, false, true] R, .B⟩ := rfl

/-- Unit `1110000`, head arriving from the left in state D: after 30 steps it leaves to the right, and `00` is left. -/
theorem unit_1110000_LD (L R : Tape) :
    steps 30 ⟨app [] L, app [false, true, true, true, false, false, false, false, true, false, true] R, .D⟩ =
      some ⟨app [true, false, false, true, false, true, false, true, false, true] L, app [true] R, .B⟩ := rfl

/-- Unit `1110100`, head arriving from the left in state A: after 7 steps it leaves to the left, and `111010100` is left. -/
theorem unit_1110100_LA (L R : Tape) :
    steps 7 ⟨app [false, true, false] L, app [false, true, true, true, false, true, false, false, true] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, true, false, true, false, false, true] R, .B⟩ := rfl

/-- Unit `1110100`, head arriving from the left in state D: after 9 steps it leaves to the right, and `0001011` is left. -/
theorem unit_1110100_LD (L R : Tape) :
    steps 9 ⟨app [] L, app [false, true, true, true, false, true, false, false, true, false] R, .D⟩ =
      some ⟨app [false, true, true, false, true, false, false, false, true] L, app [false] R, .D⟩ := rfl

/-- Unit `111010000`, head arriving from the left in state A: after 7 steps it leaves to the left, and `11101010000` is left. -/
theorem unit_111010000_LA (L R : Tape) :
    steps 7 ⟨app [false, true, false] L, app [false, true, true, true, false, true, false, false, false, false, true] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, true, false, true, false, false, false, false, true] R, .B⟩ := rfl

/-- Unit `111010000`, head arriving from the left in state D: after 12 steps it leaves to the right, and `000100` is left. -/
theorem unit_111010000_LD (L R : Tape) :
    steps 12 ⟨app [] L, app [false, true, true, true, false, true, false, false, false, false, true] R, .D⟩ =
      some ⟨app [true, false, false, true, false, false, false, true] L, app [true, false, true] R, .A⟩ := rfl

/-- Unit `111010100`, head arriving from the left in state A: after 7 steps it leaves to the left, and `11101010100` is left. -/
theorem unit_111010100_LA (L R : Tape) :
    steps 7 ⟨app [false, true, false] L, app [false, true, true, true, false, true, false, true, false, false, true] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, true, false, true, false, true, false, false, true] R, .B⟩ := rfl

/-- Unit `111010100`, head arriving from the left in state D: after 28 steps it leaves to the right, and `11101010100` is left. -/
theorem unit_111010100_LD (L R : Tape) :
    steps 28 ⟨app [false] L, app [false, true, true, true, false, true, false, true, false, false, true, false, true] R, .D⟩ =
      some ⟨app [true, false, false, true, false, true, false, true, false, true, true, true, false] L, app [true] R, .B⟩ := rfl

/-- Unit `11101010000`, head arriving from the left in state A: after 7 steps it leaves to the left, and `1110101010000` is left. -/
theorem unit_11101010000_LA (L R : Tape) :
    steps 7 ⟨app [false, true, false] L, app [false, true, true, true, false, true, false, true, false, false, false, false, true] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, true, false, true, false, true, false, false, false, false, true] R, .B⟩ := rfl

/-- Unit `11101010000`, head arriving from the left in state D: after 50 steps it leaves to the right, and `00` is left. -/
theorem unit_11101010000_LD (L R : Tape) :
    steps 50 ⟨app [] L, app [false, true, true, true, false, true, false, true, false, false, false, false, true, false, true] R, .D⟩ =
      some ⟨app [true, false, false, true, false, true, false, true, false, true, false, true, false, true] L, app [true] R, .B⟩ := rfl

/-- Unit `11101010100`, head arriving from the left in state A: after 7 steps it leaves to the left, and `1110101010100` is left. -/
theorem unit_11101010100_LA (L R : Tape) :
    steps 7 ⟨app [false, true, false] L, app [false, true, true, true, false, true, false, true, false, true, false, false, true] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, true, false, true, false, true, false, true, false, false, true] R, .B⟩ := rfl

/-- Unit `11101010100`, head arriving from the left in state D: after 13 steps it leaves to the right, and `00010101011` is left. -/
theorem unit_11101010100_LD (L R : Tape) :
    steps 13 ⟨app [] L, app [false, true, true, true, false, true, false, true, false, true, false, false, true, false] R, .D⟩ =
      some ⟨app [false, true, true, false, true, false, true, false, true, false, false, false, true] L, app [false] R, .D⟩ := rfl

/-- Unit `1110101010000`, head arriving from the left in state A: after 7 steps it leaves to the left, and `111010101010000` is left. -/
theorem unit_1110101010000_LA (L R : Tape) :
    steps 7 ⟨app [false, true, false] L, app [false, true, true, true, false, true, false, true, false, true, false, false, false, false, true] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, true, false, true, false, true, false, true, false, false, false, false, true] R, .B⟩ := rfl

/-- Unit `1110101010000`, head arriving from the left in state D: after 16 steps it leaves to the right, and `0001010100` is left. -/
theorem unit_1110101010000_LD (L R : Tape) :
    steps 16 ⟨app [] L, app [false, true, true, true, false, true, false, true, false, true, false, false, false, false, true] R, .D⟩ =
      some ⟨app [true, false, false, true, false, true, false, true, false, false, false, true] L, app [true, false, true] R, .A⟩ := rfl

/-- Unit `1110101010100`, head arriving from the left in state A: after 7 steps it leaves to the left, and `111` and `00` is left. -/
theorem unit_1110101010100_LA (L R : Tape) :
    steps 7 ⟨app [false, true, false] L, app [false, true, true, true, false, true, false, true, false, true, false, true, false, false, true] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, false, true] R, .B⟩ := rfl

/-- Unit `1110101010100`, head arriving from the left in state D: after 40 steps it leaves to the right, and `111` and `00` is left. -/
theorem unit_1110101010100_LD (L R : Tape) :
    steps 40 ⟨app [false] L, app [false, true, true, true, false, true, false, true, false, true, false, true, false, false, true, false, true] R, .D⟩ =
      some ⟨app [true, false, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false] L, app [true] R, .B⟩ := rfl

/-- Unit `111010101010000`, head arriving from the left in state A: after 7 steps it leaves to the left, and `111` and `0000` is left. -/
theorem unit_111010101010000_LA (L R : Tape) :
    steps 7 ⟨app [false, true, false] L, app [false, true, true, true, false, true, false, true, false, true, false, true, false, false, false, false, true] R, .A⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, true] R, .B⟩ := rfl

/-- Unit `111010101010000`, head arriving from the left in state D: after 70 steps it leaves to the right, and `00` is left. -/
theorem unit_111010101010000_LD (L R : Tape) :
    steps 70 ⟨app [] L, app [false, true, true, true, false, true, false, true, false, true, false, true, false, false, false, false, true, false, true] R, .D⟩ =
      some ⟨app [true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] L, app [true] R, .B⟩ := rfl

/-- Unit `00`, head arriving from the right in state C: after 8 steps it leaves to the left, and `11100` is left. -/
theorem unit_00_RC (L R : Tape) :
    steps 8 ⟨app [false, false, true, false, true, false, true, false] L, app [true] R, .C⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, false, true, false] R, .B⟩ := rfl

/-- Unit `11`, head arriving from the right in state B: after 4 steps it leaves to the right, and `00` is left. -/
theorem unit_11_RB (L R : Tape) :
    steps 4 ⟨app [true, true, false, true] L, app [false] R, .B⟩ =
      some ⟨app [true, false, false, true] L, app [true] R, .A⟩ := rfl

/-- Unit `000`, head arriving from the right in state C: after 6 steps it leaves to the right, and `111` is left. -/
theorem unit_000_RC (L R : Tape) :
    steps 6 ⟨app [false, false, false, true, false] L, app [true] R, .C⟩ =
      some ⟨app [false, true, true, true, false] L, app [false] R, .D⟩ := rfl

/-- Unit `111`, head arriving from the right in state B: after 2 steps it leaves to the right, and no unit (plain background) is left. -/
theorem unit_111_RB (L R : Tape) :
    steps 2 ⟨app [true, true, true, false] L, app [false] R, .B⟩ =
      some ⟨app [true, false] L, app [true, false, true] R, .B⟩ := rfl

/-- Unit `000100`, head arriving from the right in state C: after 14 steps it leaves to the left, and `1110000` is left. -/
theorem unit_000100_RC (L R : Tape) :
    steps 14 ⟨app [false, false, true, false, false, false, true, false, true, false] L, app [true] R, .C⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, false, false, false, true, false] R, .B⟩ := rfl

/-- Unit `0001011`, head arriving from the right in state B: after 4 steps it leaves to the right, and `000100` is left. -/
theorem unit_0001011_RB (L R : Tape) :
    steps 4 ⟨app [true, true, false, true, false, false, false, true] L, app [false] R, .B⟩ =
      some ⟨app [true, false, false, true, false, false, false, true] L, app [true] R, .A⟩ := rfl

/-- Unit `1110100`, head arriving from the right in state C: after 12 steps it leaves to the left, and `1110100` is left. -/
theorem unit_1110100_RC (L R : Tape) :
    steps 12 ⟨app [false, false, true, false, true, true, true, false, true, false] L, app [true] R, .C⟩ =
      some ⟨app [] L, app [false, false, true, true, true, false, true, false, false, true, false] R, .B⟩ := rfl

/-- Unit `0001010100`, head arriving from the right in state C: after 29 steps it leaves to the right, and `11101110100` is left. -/
theorem unit_0001010100_RC (L R : Tape) :
    steps 29 ⟨app [false, false, true, false, true, false, true, false, false, false, true, false] L, app [true, true] R, .C⟩ =
      some ⟨app [true, false, false, true, false, true, true, true, false, true, true, true, false] L, app [true] R, .B⟩ := rfl

/-- Unit `00010101011`, head arriving from the right in state B: after 4 steps it leaves to the right, and `0001010100` is left. -/
theorem unit_00010101011_RB (L R : Tape) :
    steps 4 ⟨app [true, true, false, true, false, true, false, true, false, false, false, true] L, app [false] R, .B⟩ =
      some ⟨app [true, false, false, true, false, true, false, true, false, false, false, true] L, app [true] R, .A⟩ := rfl

/-- Unit `11101010100`, head arriving from the right in state C: after 20 steps it leaves to the left, and `1110100` is left. -/
theorem unit_11101010100_RC (L R : Tape) :
    steps 20 ⟨app [false, false, true, false, true, false, true, false, true, true, true, false] L, app [true] R, .C⟩ =
      some ⟨app [true, false] L, app [false, false, true, true, true, false, true, false, false, true, false] R, .B⟩ := rfl

/-- Unit `11101110100`, head arriving from the right in state C: after 22 steps it leaves to the right, and `0001011` is left. -/
theorem unit_11101110100_RC (L R : Tape) :
    steps 22 ⟨app [false, false, true, false, true, true, true, false, true, true, true, false] L, app [true] R, .C⟩ =
      some ⟨app [false, true, true, false, true, false, false, false, true, false, true, false] L, app [false] R, .D⟩ := rfl

end H138104
