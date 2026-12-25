import HaltWord
import NoSeal

/-!
# Moves of the walls for 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD

The tape is a sea `1010…` cut by *walls*, two equal neighbours `00` or `11`.  Going right in state D the head reads the
tape in pairs.  Pairs `10` and `01` are crossed, in any order, and each is turned into the other (`pass`), so a wall
between two pairs only changes its type and stays where it is.  Only a wall inside a pair turns the head, and a wall can move from between pairs to
inside a pair only at a *stray cell*, an odd gap between walls.  The turns are listed below; the last one is the halt.
-/

namespace H180739

open TM

/-- The pairs `b, not b`, one after the other. -/
def pairs : List Bool → List Bool
  | [] => []
  | b :: bs => b :: (!b) :: pairs bs

/-- D crosses any row of pairs, turning every `10` into `01` and back.  (The left tape is read from the head outwards, so the
pair `not b, b` that is left behind reads `b, not b`.) -/
theorem pass (bs : List Bool) : ∀ L R : Tape,
    Runs ⟨L, app (pairs bs) R, .D⟩ ⟨app (pairs bs.reverse) L, R, .D⟩ := by
  have happ : ∀ (as : List Bool) (b : Bool), pairs (as ++ [b]) = pairs as ++ [b, !b] := by
    intro as b
    induction as with
    | nil => rfl
    | cons a as ih => simp [pairs, ih]
  induction bs with
  | nil => exact fun L R => .refl _
  | cons b bs ih =>
    intro L R
    have h : Runs ⟨L, app (pairs (b :: bs)) R, .D⟩ ⟨app [b, !b] L, app (pairs bs) R, .D⟩ := by
      cases b <;> exact ⟨2, rfl⟩
    rw [List.reverse_cons, happ, ← app_app]
    exact h.trans (ih _ _)

/-- Wall `11` inside a pair: the head turns left. -/
theorem turn11 (L R : Tape) : Runs ⟨L, app [true, true] R, .D⟩ (enter .E L (app [true, false] R)) := ⟨3, rfl⟩

/-- `000` at the start of a pair: the head turns left. -/
theorem turn000 (L R : Tape) :
    Runs ⟨L, app [false, false, false] R, .D⟩ (enter .E L (app [true, false, true] R)) := ⟨7, rfl⟩

/-- `001` after a pair `01` was crossed: the head goes back over the pairs behind it. -/
theorem turn001_a (L R : Tape) :
    Runs ⟨app [false, true] L, app [false, false, true] R, .D⟩ (enter .D L (app [true, true, true, true, true] R)) := ⟨7, rfl⟩

/-- `001` after the pairs `10`, `10` were crossed. -/
theorem turn001_b (L R : Tape) :
    Runs ⟨app [true, false, true] L, app [false, false, true] R, .D⟩
      (enter .D L (app [true, true, true, true, true, true] R)) := ⟨8, rfl⟩

/-- `001` after the pairs `01`, `10` were crossed: the halt. -/
theorem turn001_halt (L R : Tape) :
    ∃ c, steps 7 ⟨app [true, false, false] L, app [false, false, true] R, .D⟩ = some c ∧ step c = none :=
  ⟨_, rfl, rfl⟩

/-- Going left in state E, the head turns right at a 0. -/
theorem back0 (L R : Tape) : Runs (enter .E (cons false L) R) (leave .D (cons true L) R) := ⟨1, rfl⟩

/-- Going left in state E, the head turns right at `11`, onto the cell before it. -/
theorem back11 (L R : Tape) :
    Runs (enter .E (app [true, true] L) R) (enter .D L (app [false, false] R)) := ⟨2, rfl⟩

end H180739

#print axioms H180739.pass
