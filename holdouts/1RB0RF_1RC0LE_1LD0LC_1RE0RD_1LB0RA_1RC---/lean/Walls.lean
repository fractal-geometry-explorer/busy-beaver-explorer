import Opening

/-!
# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: how new walls and new letters are made

Written by hand, on top of `Zone.lean` and `Opening.lean` (words are read there as here).

* `birth`: on its way in, the head meets the gate `0101100`; it leaves `0101101` and `101` there and goes back out.  This
  is a `Ret`, so the text behind the head is put back, and it has gained the letter `v` (`text_grows`).
* `extra_wall`: an extra `101` in front of a letter is written, on the way in, as a wall: `010010` if the letter is `u`,
  `0010010` if it is `v`.
* `wall_made`: the two together.  A gate in front of a letter gives a new letter on this visit and a new wall on the next.

The twin 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- has the same rules in a mirror.
-/

namespace H112382

open TM

set_option maxRecDepth 20000

/-- The gate: seven cells, a letter `v` but for the last one. -/
def gate : List Bool := [false, true, false, true, true, false, false]

/-- **A letter is made.**  At the gate the head turns and leaves a `v` and an extra `101`; the rest `R` is not read. -/
theorem birth (R : Tape) : Ret 107 (app gate R) (app (letIn true) (app [true, false, true] R)) := by
  intro X
  show steps 107 (at_ (app foot X) (app gate R)) = some (at_ X (app hdr (app (letIn true) (app [true, false, true] R))))
  rfl

theorem zone_append (w w' : List Bool) (R : Tape) : zone (w ++ w') R = zone w (zone w' R) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.cons_append, zone, ih]

/-- With the gate at the inner edge, one visit adds the letter `v` to the stored text and leaves an extra `101` behind it. -/
theorem text_grows (w : List Bool) (R : Tape) :
    steps (107 + 102 * (w.length + 1)) (atEnd w (app gate R)) = some (atEnd (w ++ [true]) (app [true, false, true] R)) := by
  have h := zone_visit (birth R) w
  rw [h]
  simp only [atEnd, zone_append]
  rfl

/-- The wall that an extra `101` in front of the letter `a` turns into: `010010` for `u`, `0010010` for `v`. -/
def wallOf : Bool → List Bool
  | false => [false, true, false, false, true, false]
  | true => [false, false, true, false, false, true, false]

/-- **A wall from an extra `101`.**  On the way in, `101` and a letter `a` are written as a wall, behind any letters
`w` that follow. -/
theorem extra_wall (a : Bool) (w : List Bool) (X R : Tape) : ∃ n,
    steps n (at_ (app [false, false, false, true, false, false] (app [true, false, true, false, true] X)) (app [true, false, true] (app (letIn a) (zone w R)))) =
      some (at_ (app foot (crossed w (app (wallOf a) (app [true, false, true] X)))) R) := by
  have h1 : ∃ k, steps k (at_ (app [false, false, false, true, false, false] (app [true, false, true, false, true] X)) (app [true, false, true] (app (letIn a) (zone w R)))) =
      some (at_ (app [false, false, false, true, false, false] (app [true, false, true, false, true] (app (wallOf a) (app [true, false, true] X)))) (zone w R)) := by
    cases a
    · exact ⟨95, rfl⟩
    · exact ⟨42, rfl⟩
  obtain ⟨k, h1⟩ := h1
  obtain ⟨n, _, h2⟩ := inward w (app [true, false, true, false, true] (app (wallOf a) (app [true, false, true] X))) R
  rw [recut] at h2
  exact ⟨k + n, steps_seq trans h1 h2⟩

/-- **A wall is made.**  Let the inner edge of the stored text `w₀` be at a gate with a letter `a` and more letters `w`
behind it.  On this visit the gate becomes `v` and `101`; on the next way in, the `101` is written as a wall. -/
theorem wall_made (a : Bool) (w₀ w : List Bool) (R : Tape) : ∃ n,
    steps n (atEnd w₀ (app gate (app (letIn a) (zone w R)))) =
      some (at_ (app foot (crossed w (app (wallOf a) (app [true, false, true] (crossed (w₀ ++ [true]) blank))))) R) := by
  have h1 := text_grows w₀ (app (letIn a) (zone w R))
  obtain ⟨m, _, h2⟩ := leave (w₀ ++ [true]) (app [true, false, true] (app (letIn a) (zone w R)))
  obtain ⟨b, h3⟩ := extra_wall a w (crossed (w₀ ++ [true]) blank) R
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

end H112382
