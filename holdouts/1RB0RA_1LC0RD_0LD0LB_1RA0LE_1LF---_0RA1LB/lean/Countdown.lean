import Machine

/-!
# The countdown at the right end of 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB

At the far right the tape often ends in `tail m` = `00 (10)^m 1` and then only blank cells. The head comes to it from
the left in state A or in state D.

* `visit_A`, `visit_B`: a visit in state A and the next one in state B turn `tail (m+1)` into `tail m`, with `1 1` in front.
* `visit_B_again`: every further visit in state B moves that front two cells to the left and does not touch the tail, so
  `tail m` is left standing alone.
* `halts_at_zero`: in state D at `tail 0` the machine halts after 18 steps, whatever stands to the left.
-/

namespace H65987

open TM

/-- `00 (10)^m 1` and blank tape. -/
def tl (m : Nat) : Tape := app [false, false] (rep m [true, false] (cons true blank))

/-- A visit in state A: three steps, whatever stands left and right of the two zeros. -/
theorem visit_A (c : Bool) (L X : Tape) :
    steps 3 ⟨cons c L, app [false, false] X, .A⟩ = some ⟨L, app [c, false, true] X, .B⟩ := by
  cases c <;> rfl

/-- A visit in state B to `1 1`, with a 1 on the left: four steps, and the rest `X` of the tape is not touched. -/
theorem visit_B_again (c : Bool) (L X : Tape) :
    steps 4 ⟨app [true, c] L, app [true, true] X, .B⟩ = some ⟨L, app [c, true, true, false] X, .B⟩ := by
  cases c <;> rfl

/-- After the visit in state A the cells `1 1 0 (10)^m 1` stand at the end; the visit in state B leaves `tl m` there. -/
theorem visit_B (m : Nat) (c : Bool) (L : Tape) :
    steps 4 ⟨app [true, c] L, app [true, true, false] (rep m [true, false] (cons true blank)), .B⟩ =
      some ⟨L, app [c, true, true] (tl m), .B⟩ := by
  cases c <;> rfl

/-- The visit in state A to `tl (m+1)`, in the form in which `visit_B` goes on. -/
theorem visit_A_tail (m : Nat) (c : Bool) (L : Tape) :
    steps 3 ⟨cons c L, tl (m + 1), .A⟩ =
      some ⟨L, app [c, false] (app [true, true, false] (rep m [true, false] (cons true blank))), .B⟩ := by
  cases c <;> rfl

/-- State D at `tl 0`, that is at `0 0 1` and then blank tape: the machine halts, for every tape `L` on the left. -/
theorem halts_at_zero (L : Tape) : Halts trans ⟨L, tl 0, .D⟩ :=
  ⟨18, _, rfl, rfl⟩

end H65987

#print axioms H65987.visit_A_tail
#print axioms H65987.visit_B
#print axioms H65987.halts_at_zero
