import Machine
import TM.DigitVisit

/-!
# The visits of the growing end, for every word of pairs

This machine is `1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA` started in another state, up to one detour, so its growing end makes
the same visits: `B` on a blank cell turns the word of digits `S` of the pairs `11`, `10` into `G S`.  `moves` lists the head's
moves over pairs that `tools/lean/TM/DigitVisit.lean` asks for (`F` there is this machine's `B`, `B` there its `D`).
-/

namespace H130302

open TM TM.DigitVisit

/-- `D` in front of a digit of 2 or more: the digit is erased. -/
theorem digit (k : Nat) (L R : Tape) :
    steps (3 + ((k + 4) * 2 + 13)) ⟨cons true (cons true L), cons true (cons false (rep (k + 2) [true, true] (cons true (cons false R)))), .D⟩ =
      some ⟨app [true, true, true, true, true, true, false] (rep k [false, false] (app [false, false, true] L)), R, .D⟩ := by
  have e : cons true (cons true (cons true (rep (k + 2) [true, true] (cons true (cons false R))))) =
      rep (k + 4) [true, true] (cons false R) := by
    have h := rep_rotate (k + 2) [true] [true, true] [true, true] rfl (cons true (cons false R))
    have h' := rep_app_comm (k + 2) [true, true] (cons false R)
    show cons true (cons true (app [true] (rep (k + 2) [true, true] (cons true (cons false R))))) = _
    rw [h]
    show cons true (cons true (rep (k + 2) [true, true] (app [true, true] (cons false R)))) = _
    rw [h']; rfl
  have h₀ : steps 3 ⟨cons true (cons true L), cons true (cons false (rep (k + 2) [true, true] (cons true (cons false R)))), .D⟩ =
      some ⟨cons true L, rep (k + 4) [true, true] (cons false R), .F⟩ := by rw [← e]; rfl
  have c : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .F⟩ = some ⟨app [] (app [false, false] L), R, .F⟩ := fun _ _ => rfl
  have h₁ : steps ((k + 4) * 2) ⟨cons true L, rep (k + 4) [true, true] (cons false R), .F⟩ =
      some ⟨rep (k + 4) [false, false] (cons true L), cons false R, .F⟩ := cross_r trans c (k + 4) (cons true L) (cons false R)
  have h₂ : steps 13 ⟨rep (k + 4) [false, false] (cons true L), cons false R, .F⟩ =
      some ⟨app [true, true, true, true, true, true, false] (app [false, false] (rep k [false, false] (cons true L))), R, .D⟩ := rfl
  have e' : app [false, false] (rep k [false, false] (cons true L)) = rep k [false, false] (app [false, false, true] L) :=
    (rep_app_comm k [false, false] (cons true L)).symm
  rw [e'] at h₂
  exact steps_seq trans h₀ (steps_seq trans h₁ h₂)

/-- The head's moves over pairs. -/
theorem moves : Moves trans .B .D where
  reflect L R := (Run.of (n := 3) (show steps 3 _ = _ from rfl)).le (by omega)
  flipX b L R := (Run.of (n := 2) (show steps 2 _ = _ from rfl)).le (by omega)
  flipY b L R := (Run.of (n := 2) (show steps 2 _ = _ from rfl)).le (by omega)
  right L R := Run.of (n := 1) rfl
  turn b L R := (Run.of (n := 15) (show steps 15 _ = _ from rfl)).le (by omega)
  digit1 L R := (Run.of (n := 22) (show steps 22 _ = _ from rfl)).le (by omega)
  digit k L R := (Run.of (digit k L R)).le (by omega)
  last b L := (Run.of (n := 11) (show steps 11 _ = _ from rfl)).le (by omega)

end H130302
