import Core

/-!
# How the core moves over alternating ground, and what a doubled cell does to it

The ground is `0101…`.  A sweep right in `b` flips every cell, the sweep back in `f` shifts it by one cell; both
together leave the ground as it was.  A doubled cell (`11` or `00`) is met in one of two phases:

    11   b> 1 1 -> 0 0 b>  (passed)     b> 0 1 1 -> <f 0 1 0        (turned back; the doubled cell is now a 00)
    00   passed inside `0 1 0 0 1 0`    b> 0 0 1 -> <f 1 1 1        (turned back; three doubled cells instead of one)

and the sweep back turns round at every `00` (`bounce`).  The counts hold for any length of ground and any tape around.
-/

namespace Core

open TM

theorem run_seq {a b : Nat} {x y z : Cfg Role} (h1 : run a x = some y) (h2 : run b y = some z) :
    run (a + b) x = some z := by rw [run_add a b h1]; exact h2

/-- The sweep right over the ground: every cell is flipped. -/
theorem ground_right : ∀ (n : Nat) (L R : Tape), run (4 * n) ⟨L, rep n [false, true, false, true] R, .b⟩
    = some ⟨rep n [false, true, false, true] L, R, .b⟩ := by
  intro n
  induction n with
  | zero => intro L R; rfl
  | succ n ih =>
    intro L R
    have h1 : run 4 ⟨L, rep (n + 1) [false, true, false, true] R, .b⟩
        = some ⟨app [false, true, false, true] L, rep n [false, true, false, true] R, .b⟩ := rfl
    have h2 := ih (app [false, true, false, true] L) R
    have e : 4 * (n + 1) = 4 + 4 * n := by omega
    rw [e, run_seq h1 h2, rep_app_comm]

/-- The sweep back over the flipped ground: it is as before. -/
theorem ground_left : ∀ (n : Nat) (L R : Tape),
    run (4 * n) ⟨tail (rep n [false, true, false, true] L), cons ((rep n [false, true, false, true] L) 0) R, .f⟩
    = some ⟨tail L, cons (L 0) (rep n [false, true, false, true] R), .f⟩ := by
  intro n
  induction n with
  | zero => intro L R; rfl
  | succ n ih =>
    intro L R
    have h1 : run 4 ⟨tail (rep (n + 1) [false, true, false, true] L),
          cons ((rep (n + 1) [false, true, false, true] L) 0) R, .f⟩
        = some ⟨tail (rep n [false, true, false, true] L), cons ((rep n [false, true, false, true] L) 0)
            (app [false, true, false, true] R), .f⟩ := rfl
    have h2 := ih L (app [false, true, false, true] R)
    have e : 4 * (n + 1) = 4 + 4 * n := by omega
    rw [e, run_seq h1 h2, rep_app_comm]

/-- **A `11` met in the turning phase** sends the head back and becomes a `00` one cell further right (the cell after it
is a 0 on clean ground).  The ground in front is as before.  With `R = 1 1 …` this is the three-fold shape. -/
theorem turn (n : Nat) (L R : Tape) :
    run (8 * n + 5) ⟨L, rep n [false, true, false, true] (cons false (cons true (cons true R))), .b⟩
    = some ⟨tail L, cons (L 0) (rep n [false, true, false, true] (cons false (cons true (cons false R)))), .f⟩ := by
  have h1 := ground_right n L (cons false (cons true (cons true R)))
  have h2 : run 5 ⟨rep n [false, true, false, true] L, cons false (cons true (cons true R)), .b⟩
      = some ⟨tail (rep n [false, true, false, true] L), cons ((rep n [false, true, false, true] L) 0)
          (cons false (cons true (cons false R))), .f⟩ := rfl
  have h3 := ground_left n L (cons false (cons true (cons false R)))
  have e : 8 * n + 5 = 4 * n + (5 + 4 * n) := by omega
  rw [e]; exact run_seq h1 (run_seq h2 h3)

/-- **A `00` met in the turning phase** sends the head back and becomes `1111`: three doubled cells. -/
theorem burst (n : Nat) (L R : Tape) :
    run (8 * n + 3) ⟨L, rep n [false, true, false, true] (cons false (cons false (cons true R))), .b⟩
    = some ⟨tail L, cons (L 0) (rep n [false, true, false, true] (cons true (cons true (cons true R)))), .f⟩ := by
  have h1 := ground_right n L (cons false (cons false (cons true R)))
  have h2 : run 3 ⟨rep n [false, true, false, true] L, cons false (cons false (cons true R)), .b⟩
      = some ⟨tail (rep n [false, true, false, true] L), cons ((rep n [false, true, false, true] L) 0)
          (cons true (cons true (cons true R))), .f⟩ := rfl
  have h3 := ground_left n L (cons true (cons true (cons true R)))
  have e : 8 * n + 3 = 4 * n + (3 + 4 * n) := by omega
  rw [e]; exact run_seq h1 (run_seq h2 h3)

/-- A `11` met in the other phase is passed and becomes `00`. -/
theorem pass11 (L R : Tape) : run 2 ⟨L, cons true (cons true R), .b⟩ = some ⟨cons false (cons false L), R, .b⟩ := rfl

/-- A `00` met in the other phase is passed and becomes `11`. -/
theorem pass00 (L R : Tape) : run 6 ⟨L, app [false, true, false, false, true, false] R, .b⟩
    = some ⟨app [true, false, true, true, false, true] L, R, .b⟩ := rfl

/-- The sweep back turns round at every `00` and leaves `11` there. -/
theorem bounce (L R : Tape) : run 2 ⟨cons false L, cons false R, .f⟩ = some ⟨cons true L, cons true R, .b⟩ := rfl

end Core
