import Zone

/-!
# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: how the stored text is opened, and where the head is sent back

Written by hand, on top of `Zone.lean`.  The head goes out through a crossed text (letters `letOut`, nearest cell
first) behind the header `1110010`.  What it does depends on how many cells lie between the header and the next `00`,
counted mod 6:

* 0: the text is put back 3 cells further out (`outward` in `Zone.lean`);
* 4: the text is opened (`opening`): no letter moves, and every `v` is written as a new seven-cell word;
* 2: the head is sent back after the letters `u` it has passed (`wall_visit`), and the wall is used up.

The last two are proved here, for every text.  The twin 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- has the same rules in a mirror.
-/

namespace H112382

open TM

set_option maxRecDepth 20000

/-- The two letters nearest cell first, cut so that the opening sweep can read them: `u = 101010`, `v = 1010100`. -/
def letOp : Bool → List Bool
  | false => [true, false, true, false, true, false]
  | true => [true, false, true, false, true, false, false]

/-- A crossed text in these letters: the last letter of the word is nearest. -/
def shut : List Bool → Tape → Tape
  | [], X => X
  | a :: w, X => shut w (app (letOp a) X)

/-- The header of the opening sweep.  Its first cell says whether the head has already taken in one cell more. -/
def hdrOp (b : Bool) : List Bool := b :: [true, true, false, false, true, false]

/-- The text still to be read, without the cell that is already taken in. -/
def ahead (b : Bool) (X : Tape) : Tape := cond b (tail X) X

/-- The header after the letters of `w` (read from its last letter to its first): `1` after `u`, `0` after `v`. -/
def after (b : Bool) : List Bool → Bool
  | [] => b
  | a :: _ => !a

/-- What the opening sweep writes for a letter: `010110` behind the header `1`, `0010010` behind the header `0`. -/
def letNew : Bool → List Bool
  | true => [false, true, false, true, true, false]
  | false => [false, false, true, false, false, true, false]

/-- The opened text: the letter `a` is written in the form that its inner neighbour sets, so the word is
kept, one place further on. -/
def opened (b : Bool) : List Bool → Tape → Tape
  | [], R => R
  | _ :: w, R => app (letNew (after b w)) (opened b w R)

theorem shut_head (w : List Bool) (X : Tape) : ∃ Y, shut w (cons true X) = cons true Y := by
  induction w generalizing X with
  | nil => exact ⟨X, rfl⟩
  | cons a w ih => cases a <;> exact ih _

/-- One letter of the opening sweep. -/
theorem open_letter (a b : Bool) (X R : Tape) : ∃ n, 0 < n ∧
    steps n (at_ (ahead b (app (letOp a) (cons true X))) (app (hdrOp b) (cons false R))) =
      some (at_ (ahead (!a) (cons true X)) (app (hdrOp (!a)) (app (letNew b) (cons false R)))) := by
  cases a <;> cases b
  · exact ⟨11, by decide, rfl⟩
  · exact ⟨18, by decide, rfl⟩
  · exact ⟨11, by decide, rfl⟩
  · exact ⟨18, by decide, rfl⟩

/-- Every opened text starts with a 0, as the rest behind it does. -/
theorem opened_head (b : Bool) (w : List Bool) (R : Tape) : ∃ R', opened b w (cons false R) = cons false R' := by
  cases w with
  | nil => exact ⟨R, rfl⟩
  | cons a w => simp only [opened]; cases after b w <;> exact ⟨_, rfl⟩

/-- **The opening sweep.**  For every word `w` the head runs out through the whole text without a halt, moves no
letter, and leaves the word written in the new letters. -/
theorem opening (b : Bool) (w : List Bool) (X R : Tape) : ∃ n, w.length ≤ n ∧
    steps n (at_ (ahead b (shut w (cons true X))) (app (hdrOp b) (cons false R))) =
      some (at_ (ahead (after b w) (cons true X)) (app (hdrOp (after b w)) (opened b w (cons false R)))) := by
  induction w generalizing X with
  | nil => exact ⟨0, Nat.le_refl _, rfl⟩
  | cons a w ih =>
    obtain ⟨X', hX⟩ : ∃ X', app (letOp a) (cons true X) = cons true X' := by cases a <;> exact ⟨_, rfl⟩
    obtain ⟨n, hn, h1⟩ := ih X'
    obtain ⟨R', hR⟩ := opened_head b w R
    obtain ⟨k, hk, h2⟩ := open_letter a (after b w) X R'
    rw [← hR, hX] at h2
    refine ⟨n + k, by simp; omega, ?_⟩
    show steps (n + k) (at_ (ahead b (shut w (app (letOp a) (cons true X)))) _) = _
    rw [hX]
    exact steps_seq trans h1 h2

/-- A wall: the head comes out to `010010` and is sent back; the wall has become `101`. -/
theorem wall (X R : Tape) :
    steps 148 (at_ (app [false, true, false, false, true, false] X) (app hdr R)) =
      some (at_ (app [false, false, false, true, false, false] (app [true, false, true, false, true] (app [true, false, true] X))) R) := rfl

/-- The second kind of wall: the head comes out to `0010010`, and the wall has become `0101`. -/
theorem wall₂ (X R : Tape) :
    steps 148 (at_ (app [false, false, true, false, false, true, false] X) (app hdr R)) =
      some (at_ (app [false, false, false, true, false, false] (app [true, false, true, false, true] (app [false, true, false, true] X))) R) := rfl

theorem wall_visit_of {W V : List Bool} (X : Tape) (h : ∀ R, steps 148 (at_ (app W X) (app hdr R)) =
      some (at_ (app [false, false, false, true, false, false] (app [true, false, true, false, true] (app V X))) R)) (w : List Bool) (R : Tape) :
    steps (148 + 102 * w.length) (at_ (crossed w (app W X)) (app hdr R)) =
      some (at_ (app foot (crossed w (app V X))) R) := by
  obtain ⟨n, hn, h3⟩ := inward w (app [true, false, true, false, true] (app V X)) R
  rw [recut] at h3
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (outward w (app W X) R) (h (zone w R))) h3)

/-- **A visit to a wall.**  The text between the inner edge and a wall is crossed twice and moves 3 cells out, like the
stored text at the end of the tape; the wall `010010` is replaced by `101`. -/
theorem wall_visit (w : List Bool) (X R : Tape) :
    steps (148 + 102 * w.length) (at_ (crossed w (app [false, true, false, false, true, false] X)) (app hdr R)) =
      some (at_ (app foot (crossed w (app [true, false, true] X))) R) :=
  wall_visit_of (W := [false, true, false, false, true, false]) (V := [true, false, true]) X (wall X) w R

/-- The same for the second kind of wall: `0010010` is replaced by `0101`. -/
theorem wall_visit₂ (w : List Bool) (X R : Tape) :
    steps (148 + 102 * w.length) (at_ (crossed w (app [false, false, true, false, false, true, false] X)) (app hdr R)) =
      some (at_ (app foot (crossed w (app [false, true, false, true] X))) R) :=
  wall_visit_of (W := [false, false, true, false, false, true, false]) (V := [false, true, false, true]) X (wall₂ X) w R

end H112382
