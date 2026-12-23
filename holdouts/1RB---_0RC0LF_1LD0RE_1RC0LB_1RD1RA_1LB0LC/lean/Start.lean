import TripRules3
import Trip

/-! # The start-up of a cycle of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC, in the boundary shape

`startup` (`TripRules3.lean`) ends in the boundary shape of the conveyor step, written with other cuts of the same
cells. Here it is restated with `tripStart`, so that the conveyor steps apply to its end. -/

namespace H29687

open TM

/-- **The start-up of a cycle.** After the turnaround the counter `(001)^(2n+5)` is the only entry right of the
boundary, and the list on the left ends with the blocks `1110 (110)^(2j+2)`, `1110 (110)^(2i+2)`,
`1110 (110)^(2k+2)`, `1110 (110)^(2x+2)` and `1 10110111`. The next boundary shape has the front `(001)^(2i+3)` and
the entries `(001)^(2k+4)` and `(001)^(2x+6)` on the right, the same counter, and one `110` less in the fourth
block. No sizes are compared. -/
theorem startup_trip (i j k n x : Nat) (L : Tape) :
    steps (30 * i + 78 * k + 36 * n + 102 * x + 674)
      ⟨app [true, true, true, false, true, true, false, true, true]
        (rep (x + 1) [false, true, true, false, true, true] (app [false, true, true, true]
        (rep (k + 1) [false, true, true, false, true, true] (app [false, true, true, true]
        (rep (i + 1) [false, true, true, false, true, true] (app [false, true, true, true]
        (rep (j + 1) [false, true, true, false, true, true] (app [false, true, true, true] L)))))))),
       cons false (cons true (rep (n + 2) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))), .B⟩ =
      some (tripStart (i + 1) (k + 1) (x + 2) []
        (app [false, true, true] (rep j [false, true, true, false, true, true] (app [false, true, true, true] L)))
        (rep (n + 2) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))) := by
  have e1 : ∀ (m : Nat) (Y : Tape), cons false (rep m [false, true, false, false, true, false] Y) =
      rep m [false, false, true, false, false, true] (cons false Y) :=
    fun m Y => rep_rotate m [false] [false, true, false, false, true, false] [false, false, true, false, false, true] rfl Y
  have e2 : ∀ (m : Nat) (Y : Tape), cons false (cons false (rep m [true, false, false, true, false, false] Y)) =
      rep m [false, false, true, false, false, true] (cons false (cons false Y)) :=
    fun m Y => rep_rotate m [false, false] [true, false, false, true, false, false] [false, false, true, false, false, true] rfl Y
  have e3 : ∀ (m : Nat) (Y : Tape), cons false (cons false (cons true (rep m [false, false, true, false, false, true] Y))) =
      rep m [false, false, true, false, false, true] (cons false (cons false (cons true Y))) :=
    fun m Y => rep_rotate m [false, false, true] [false, false, true, false, false, true] [false, false, true, false, false, true] rfl Y
  have h := startup i j k n x L
  simp only [tripStart, fE, sq, e1, e2, e3, rep_succ, app_cons, app_nil] at h ⊢
  exact h

/-- **One step of the transfer back.** When the list on the left has run out, the entries on the right go back to
the left one at a time, unchanged: at `1 1 D> 0 1 (001)^(2u+2) 1 (001)^(2v+2) 0 (001)^(2w+3)` the entry
`(001)^(2u+2)` becomes the block `(011)^(2u+3) 1` on the left (nearest cell first), and the next entry loses one
`001` and gets the marker `1`. No sizes are compared, and what follows on either side is arbitrary. -/
theorem shift_step (u v w : Nat) (L R : Tape) :
    steps (6 * u + 12 * v + 24)
      ⟨cons true (cons true L), cons false (cons true (rep (u + 1) [false, false, true, false, false, true] (cons true
        (rep (v + 1) [false, false, true, false, false, true] (cons false
        (rep (w + 1) [false, false, true, false, false, true] (cons false (cons false (cons true R))))))))), .D⟩ =
      some ⟨cons true (cons true (rep (u + 1) [false, true, true, false, true, true] (app [false, true, true, true] L))),
        cons false (cons true (rep (v + 1) [false, false, true, false, false, true] (cons true
        (rep (w + 1) [false, false, true, false, false, true] R)))), .D⟩ := by
  have e1 : ∀ (m : Nat) (Y : Tape), cons false (rep m [false, true, false, false, true, false] Y) =
      rep m [false, false, true, false, false, true] (cons false Y) :=
    fun m Y => rep_rotate m [false] [false, true, false, false, true, false] [false, false, true, false, false, true] rfl Y
  have e3 : ∀ (m : Nat) (Y : Tape), cons false (cons false (cons true (rep m [false, false, true, false, false, true] Y))) =
      rep m [false, false, true, false, false, true] (cons false (cons false (cons true Y))) :=
    fun m Y => rep_rotate m [false, false, true] [false, false, true, false, false, true] [false, false, true, false, false, true] rfl Y
  have el : cons false (cons true (rep (u + 1) [true, false, true, true, false, true] (cons true (cons true L)))) =
      rep (u + 1) [false, true, true, false, true, true] (app [false, true, true, true] L) :=
    rep_rotate (u + 1) [false, true] [true, false, true, true, false, true] [false, true, true, false, true, true] rfl
      (cons true (cons true L))
  rw [shift u v w L R, el]
  simp only [e1, e3, rep_succ, app_cons, app_nil]

end H29687
