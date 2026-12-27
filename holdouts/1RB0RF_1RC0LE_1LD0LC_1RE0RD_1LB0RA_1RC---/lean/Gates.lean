import Walls

/-!
# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: how gates are made, and the cycle of walls and gates

Written by hand, on top of `Walls.lean` (words are read there as here).

* `used_wall_leaves_gate`: a wall that has sent the head back is a `101`.  When the head next passes it on its way out,
  it leaves a gate `0101100` there, whatever lies beyond.  Two used walls and a `u` leave two gates (`two_gates`).
* `gate_behind_101`: a gate that the head meets just after an extra `101` gives another extra `101`.
* `extra_from_header`: so does a letter `u` that is passed while a `1` follows the header.
* `cycle`: a used wall, `j + 1` letters `u` and a `v`.  The head passes the used wall and leaves a gate, makes a wall of
  the `v`, is sent back by it, makes a new letter at the gate, and comes out again to the wall it has just used.

The twin 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- has the same rules in a mirror.
-/

namespace H112382

open TM

set_option maxRecDepth 20000

/-- Like `at_`, in state A. -/
def atE (outer inner : Tape) : Config := ⟨tail inner, cons (inner 0) outer, .A⟩

/-- **A gate is made.**  The head passes a used wall `101` on its way out. -/
theorem used_wall_leaves_gate (x : Bool) (X R : Tape) :
    steps 14 (at_ (app [true, false, true] (cons x X)) (app hdr R)) =
      some (atE X (cons x (app [false, true, false, false] (app gate R)))) := rfl

/-- Two used walls and a letter `u`, with `01` beyond, leave two gates. -/
theorem two_gates (X R : Tape) :
    steps 34 (at_ (app [true, false, true] (app [true, false, true] (app (letOut false) (app [false, true] X)))) (app hdr R)) =
      some (at_ X (app hdr (app gate (app gate R)))) := rfl

/-- A gate just after an extra `101` that the head has passed on its way in: the head comes out of it with a used wall of
the second kind outside and another extra `101` in front of it. -/
theorem gate_behind_101 (X R : Tape) :
    steps 184 (at_ (app [false, false, false, true, false, false] (app [true, false, false] (app [true, false, true, false, true] X))) (app gate R)) =
      some (at_ (app [false, false, false, true, false, false] (app [true, false, true, false, true] (app [false, true, false, true] (app [true, false, true] X)))) (app [true, false, true] R)) := by
  rfl

/-- A letter `u` passed while `1100` follows the seven cells `1110010` leaves an extra `101` in front of a `u`. -/
theorem extra_from_header (X R : Tape) :
    steps 18 (at_ (app (letOut false) X) (app [true, true, true, false, false, true, false] (app [true, true, false, false] R))) =
      some (at_ X (app hdr (app [true, false, true] (app (letIn false) R)))) := rfl

/-- `j` letters `u`. -/
abbrev us (j : Nat) : List Bool := List.replicate j false

/-- Two cells move through a run of `u`. -/
theorem us_shift (j : Nat) (X : Tape) :
    app [false, true] (crossed (us j) X) = crossed (us j) (app [false, true] X) := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih =>
    show app [false, true] (crossed (us j) (app (letOut false) X)) = crossed (us j) (app (letOut false) (app [false, true] X))
    rw [ih]; rfl

theorem crossed_u (j : Nat) (X : Tape) :
    app (letOut false) (crossed (us j) X) = crossed (us j) (app (letOut false) X) := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih =>
    show app (letOut false) (crossed (us j) (app (letOut false) X)) =
      crossed (us j) (app (letOut false) (app (letOut false) X))
    rw [ih]

/-- Past a used wall and a letter `u`, the head has the gate behind it. -/
theorem past_used_wall (X R : Tape) :
    steps 19 (at_ (app [true, false, true] (app (letOut false) X)) (app hdr R)) =
      some (at_ (app [false, true] X) (app hdr (app gate R))) := rfl

/-- **The cycle.**  From a used wall through a gate, a new wall and a new letter to the next used wall. -/
theorem cycle (j : Nat) (X R : Tape) :
    steps (274 + 120 * j) (at_ (app [true, false, true] (crossed (us (j + 1)) (app (letOut true) X))) (app hdr R)) =
      some (at_ (app [true, false, true] (app [true, false, true] X))
        (app hdr (zone (us j) (app (letIn true) (app [true, false, true] R))))) := by
  have e : crossed (us (j + 1)) (app (letOut true) X) = app (letOut false) (crossed (us j) (app (letOut true) X)) :=
    (crossed_u j _).symm
  have h1 := past_used_wall (crossed (us j) (app (letOut true) X)) R
  rw [← e, us_shift] at h1
  have h2 := wall_visit (us j) (app [true, false, true] X) (app gate R)
  have h3 := birth R (crossed (us j) (app [true, false, true] (app [true, false, true] X)))
  have h4 := outward (us j) (app [true, false, true] (app [true, false, true] X)) (app (letIn true) (app [true, false, true] R))
  have ht : (us j).count true = 0 := by simp [us, List.count_replicate]
  have hf : (us j).count false = j := by simp [us]
  have hl : (us j).length = j := by simp [us]
  rw [ht, hf] at h4
  rw [hl] at h2
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) h4)

end H112382
