import Machine

/-!
# 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF: the carry into the left counter moves whole blocks

Each count ends with F walking left over a run of 1s: the cells next to the engine and then the trailing 111 digits
of the left counter L (digits 000 and 111, most significant at the far left).  `carry` is the whole carry for any
length of that run: F crosses the 1s, turns at the first 0, which is the last cell of the 000 digit there, writes that
digit as 111, and D walks back right over the run, writing 0s, in 2n+7 steps.  `carry_blocks` restates it with the
run split into `c` cells next to the engine and `k` digits 111: the result has k digits 000, the 000 digit has become
111, and nothing left of that digit is read or written.  So an increment of L reads and writes only whole 3-cell
digits, and the one 0 that F reads during it has 0, 0 to its left, never the halting pattern 0, 1, 0
(`lean/Halt.lean`).
-/

namespace H51101

open TM

/-- F crosses one 1 to the left. -/
theorem f_cross1 (L R : Tape) :
    steps 1 ⟨app [true] L, app [true] R, .F⟩ = some ⟨L, app [true] (app [true] R), .F⟩ := rfl

/-- D crosses one 1 to the right, writing 0. -/
theorem d_cross1 (L R : Tape) :
    steps 1 ⟨app [] L, app [true] R, .D⟩ = some ⟨app [] (app [false] L), R, .D⟩ := rfl

/-- The turn at the 000 digit: 6 steps. -/
theorem turn (L R : Tape) :
    steps 6 ⟨app [false, false, false] L, app [true] R, .F⟩ = some ⟨app [true, true, true] L, app [true] R, .D⟩ := rfl

/-- The carry: F on the last of n+1 ones, with a 000 digit beyond them, ends with D just past the run. -/
theorem carry (n : Nat) (L R : Tape) :
    steps (2 * n + 7) ⟨rep n [true] (app [false, false, false] L), app [true] R, .F⟩ =
      some ⟨rep (n + 1) [false] (app [true, true, true] L), R, .D⟩ := by
  have h1 := cross_l trans (s := 1) (u := [true]) (w := [true]) (v := [true]) (fun L R => f_cross1 L R) n
    (app [false, false, false] L) R
  have h2 := turn L (rep n [true] R)
  have h3 := cross_r trans (s := 1) (u := []) (w := [true]) (v := [false]) (fun L R => d_cross1 L R) (n + 1)
    (app [true, true, true] L) R
  simp only [Nat.mul_one, app_nil] at h1 h3
  have h12 := steps_seq trans h1 h2
  have h123 := steps_seq trans h12 h3
  exact steps_congr trans (by omega) h123

theorem rep_three (b : Bool) (k : Nat) (s : Tape) : rep (3 * k) [b] s = rep k [b, b, b] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 + 3 * k from by omega, rep_add, ih]
    rfl

/-- The carry in digits: `c` cells of 1 next to the engine and `k` trailing digits 111 of L, then a digit 000 and the
rest `P` of L.  Afterwards the run is all 0s (`c` cells, then `k` digits 000), the 000 digit is 111, and `P` is as
before. -/
theorem carry_blocks (c k : Nat) (P R : Tape) :
    steps (2 * (c + 3 * k) + 7)
        ⟨rep c [true] (rep k [true, true, true] (app [false, false, false] P)), app [true] R, .F⟩ =
      some ⟨rep (c + 1) [false] (rep k [false, false, false] (app [true, true, true] P)), R, .D⟩ := by
  have h := carry (c + 3 * k) P R
  rw [rep_add, rep_three] at h
  rw [show c + 3 * k + 1 = (c + 1) + 3 * k from by omega, rep_add, rep_three] at h
  exact h

end H51101
