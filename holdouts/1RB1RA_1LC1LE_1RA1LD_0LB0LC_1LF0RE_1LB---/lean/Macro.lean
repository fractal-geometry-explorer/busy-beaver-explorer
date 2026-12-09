import Machine

/-!
# 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---: the tick of the two counters

The tape between restructures is a left counter `L` and a right counter `W`, both binary, both in four-cell digits.

* `L` (left of the head at a tick start) has its digits `0001` (one) and `0000` (zero), most significant on the left,
  then the fixed word `000111`, then the cell `W0` (a 1) under the head.
* `W` (right of `W0`) has its digits `1111` (one) and `1010` (zero), least significant on the left, and may hold the
  obstacle `10111110` (written `<>`), which a carry passes through unchanged.

A *tick* starts with the head in state A on `W0`.  The head adds one to `W` (it runs right over the ones and the
obstacles, turns the first zero digit into a one, and sweeps back clearing the ones), then adds one to `L` (the carry
moves left one digit per 14 steps, and an E sweep clears the ones it left behind), and comes back to `W0` in state A.
`tick` proves this for every `L` with a zero digit (`c` trailing ones) and every `W` whose carry stops at a zero digit
behind any list `ts` of one digits and obstacles: `42 + 18 c + 8 (ones in ts) + 34 (obstacles in ts)` steps.
`tick_overflow` is the tick in which `L` is all ones: `L` gains a digit at its left end (the tape passes the
configuration `C>0 1 0 1^(4j+1) 0 W` there) and all its digits become zero.

Every segment is a finite run checked by the kernel (`rfl`), chained with `cross_l` / `cross_r` for the repeated
words; no `native_decide`.  Written by hand from segments found with `py/segments.py`.
-/

namespace H9074

open TM

/-- A token of the right counter `W` that a carry passes: a one digit (`1111`) or the obstacle `<>` (`10111110`). -/
inductive Tok where
  | o
  | t
  deriving DecidableEq, Repr

/-- The cells of a token before the carry passes it. -/
def tw : Tok → List Bool
  | .o => [true, true, true, true]
  | .t => [true, false, true, true, true, true, true, false]

/-- The cells of a token after the carry has passed it: a one becomes the zero digit `1010`, `<>` is unchanged. -/
def zw : Tok → List Bool
  | .o => [true, false, true, false]
  | .t => [true, false, true, true, true, true, true, false]

/-- Tokens in front of a tape. -/
def wtape : List Tok → Tape → Tape
  | [], R => R
  | a :: ts, R => app (tw a) (wtape ts R)

/-- The same tokens after the carry. -/
def ztape : List Tok → Tape → Tape
  | [], R => R
  | a :: ts, R => app (zw a) (ztape ts R)

/-- Steps for the carry to cross a token and come back. -/
def tcost : Tok → Nat
  | .o => 8
  | .t => 34

/-- Steps of the `W` increment from the first token to the head back on `W0` in state D. -/
def wcost : List Tok → Nat
  | [] => 9
  | a :: ts => tcost a + wcost ts

/-! ## The right counter -/

theorem w_stop (L R : Tape) :
    steps 9 ⟨cons true L, app [true, false, true, false] R, .A⟩ =
      some ⟨L, cons true (app [true, true, true, true] R), .D⟩ := rfl

theorem w_a_o (L R : Tape) :
    steps 4 ⟨cons true L, app [true, true, true, true] R, .A⟩ =
      some ⟨cons true (app [true, true, true] (cons true L)), R, .A⟩ := rfl

theorem w_d_o (L X : Tape) :
    steps 4 ⟨app [true, true, true] (cons true L), cons true X, .D⟩ =
      some ⟨L, cons true (app [true, false, true, false] X), .D⟩ := rfl

theorem w_a_t (L R : Tape) :
    steps 16 ⟨cons true L, app [true, false, true, true, true, true, true, false] R, .A⟩ =
      some ⟨cons true (app [true, true, true, false, false, false, true] (cons true L)), R, .A⟩ := rfl

theorem w_d_t (L X : Tape) :
    steps 18 ⟨app [true, true, true, false, false, false, true] (cons true L), cons true X, .D⟩ =
      some ⟨L, cons true (app [true, false, true, true, true, true, true, false] X), .D⟩ := rfl

/-- The increment of `W`: the head enters the first token in state A (a 1 on its left) and comes back onto that 1
in state D, with every one digit before the stop digit cleared and the stop digit set. -/
theorem w_inc (ts : List Tok) : ∀ L R : Tape,
    steps (wcost ts) ⟨cons true L, wtape ts (app [true, false, true, false] R), .A⟩ =
      some ⟨L, cons true (ztape ts (app [true, true, true, true] R)), .D⟩ := by
  induction ts with
  | nil => intro L R; exact w_stop L R
  | cons a ts ih =>
    intro L R
    cases a with
    | o =>
      have h1 := w_a_o L (wtape ts (app [true, false, true, false] R))
      have h2 := ih (app [true, true, true] (cons true L)) R
      have h3 := w_d_o L (ztape ts (app [true, true, true, true] R))
      have h := steps_seq trans (steps_seq trans h1 h2) h3
      exact steps_congr trans (by simp only [wcost, tcost]; omega) h
    | t =>
      have h1 := w_a_t L (wtape ts (app [true, false, true, false] R))
      have h2 := ih (app [true, true, true, false, false, false, true] (cons true L)) R
      have h3 := w_d_t L (ztape ts (app [true, true, true, true] R))
      have h := steps_seq trans (steps_seq trans h1 h2) h3
      exact steps_congr trans (by simp only [wcost, tcost]; omega) h

/-! ## The left counter -/

/-- From `W0` in state D to state C on the last cell of the fixed digit `0001`. -/
theorem l_pro (L R : Tape) :
    steps 3 ⟨app [true, true, true, false, false, false] L, cons true R, .D⟩ =
      some ⟨app [false, false, false] L, app [true, false, true, false] R, .C⟩ := rfl

/-- The first carry digit (the fixed digit), when the digit on its left is a one. -/
theorem l_u1 (L R : Tape) :
    steps 14 ⟨app [false, false, false, true, false, false, false] L, app [true, false, true, false] R, .C⟩ =
      some ⟨app [false, false, false] L, app [true, false, true, true, true, true, true, false] R, .C⟩ := rfl

/-- One more carry digit: the head moves one digit left (state C on its last cell). -/
theorem l_u (L R : Tape) :
    steps 14 ⟨app [false, false, false, true] L, app [true, false, true, true, true] R, .C⟩ =
      some ⟨L, app [true, false, true, true, true] (app [true, true, true, true] R), .C⟩ := rfl

/-- The carry reaches a zero digit: it becomes a one, and an E sweep starts clearing the ones on the right. -/
theorem l_s1 (L R : Tape) :
    steps 25 ⟨app [false, false, false, false, false, false, false] L, app [true, false, true, true, true] R, .C⟩ =
      some ⟨app [false, false, false, false, false, false, false, false, true, false, false, false] L, R, .E⟩ := rfl

/-- The end of the E sweep, back to `W0` in state A. -/
theorem l_s2 (L R : Tape) :
    steps 8 ⟨app [false] L, app [true, true, false] R, .E⟩ =
      some ⟨app [true, true, true] L, cons true R, .A⟩ := rfl

/-- The whole `L` increment when the fixed digit is the only carry (the lowest digit of `L` is zero). -/
theorem l_s0 (L R : Tape) :
    steps 29 ⟨app [false, false, false, false, false, false, false] L, app [true, false, true, false] R, .C⟩ =
      some ⟨app [true, true, true, false, false, false, true, false, false, false] L, cons true R, .A⟩ := rfl

/-- The E sweep over the cleared digits. -/
theorem l_e (k : Nat) (L R : Tape) :
    steps (k * 4) ⟨app [] L, rep k [true, true, true, true] R, .E⟩ =
      some ⟨app [] (rep k [false, false, false, false] L), R, .E⟩ :=
  cross_r trans (s := 4) (u := []) (fun _ _ => rfl) k L R

/-- The carry over `k` more one digits. -/
theorem l_cross (k : Nat) (L R : Tape) :
    steps (k * 14) ⟨rep k [false, false, false, true] L, app [true, false, true, true, true] R, .C⟩ =
      some ⟨L, app [true, false, true, true, true] (rep k [true, true, true, true] R), .C⟩ :=
  cross_l trans (s := 14) (u := [true, false, true, true, true]) (fun L R => l_u L R) k L R

theorem rot3 (k : Nat) (X : Tape) :
    app [false, false, false] (rep k [true, false, false, false] X) =
      rep k [false, false, false, true] (app [false, false, false] X) :=
  rep_rotate k [false, false, false] [true, false, false, false] [false, false, false, true] rfl X

theorem rot1 (k : Nat) (X : Tape) :
    rep k [false, false, false, false] (app [false] X) = app [false] (rep k [false, false, false, false] X) :=
  (rep_rotate k [false] [false, false, false, false] [false, false, false, false] rfl X).symm

/-- The `L` increment with `k + 1` trailing one digits, from `W0` in state D back to `W0` in state A. -/
theorem l_inc_succ (k : Nat) (Lf R : Tape) :
    steps (50 + 18 * k)
      ⟨app [true, true, true, false, false, false] (rep (k + 1) [true, false, false, false]
          (app [false, false, false, false] Lf)), cons true R, .D⟩ =
      some ⟨app [true, true, true, false, false, false] (rep (k + 1) [false, false, false, false]
          (app [true, false, false, false] Lf)), cons true R, .A⟩ := by
  have h1 := l_pro (rep (k + 1) [true, false, false, false] (app [false, false, false, false] Lf)) R
  have h2 := l_u1 (rep k [true, false, false, false] (app [false, false, false, false] Lf)) R
  have h3 := l_cross k (app [false, false, false] (app [false, false, false, false] Lf))
    (app [true, true, false] R)
  rw [← rot3] at h3
  have h4 := l_s1 Lf (rep k [true, true, true, true] (app [true, true, false] R))
  have h5 := l_e k (app [false, false, false, false, false, false, false, false, true, false, false, false] Lf)
    (app [true, true, false] R)
  have h6 := l_s2 (rep k [false, false, false, false]
    (app [false, false, false, false, false, false, false, true, false, false, false] Lf)) R
  rw [← rot1] at h6
  have h := steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) h4) h5) h6
  have e : app [true, true, true] (rep k [false, false, false, false]
      (app [false, false, false, false, false, false, false, true, false, false, false] Lf)) =
      app [true, true, true, false, false, false] (rep (k + 1) [false, false, false, false]
        (app [true, false, false, false] Lf)) := by
    have r1 : rep k [false, false, false, false] (app [false, false, false]
        (app [false, false, false, false] (app [true, false, false, false] Lf))) =
        app [false, false, false] (rep k [false, false, false, false]
          (app [false, false, false, false] (app [true, false, false, false] Lf))) :=
      (rep_rotate k [false, false, false] [false, false, false, false] [false, false, false, false] rfl _).symm
    have r2 := rep_app_comm k [false, false, false, false] (app [true, false, false, false] Lf)
    calc app [true, true, true] (rep k [false, false, false, false]
          (app [false, false, false, false, false, false, false, true, false, false, false] Lf))
        = app [true, true, true] (rep k [false, false, false, false] (app [false, false, false]
            (app [false, false, false, false] (app [true, false, false, false] Lf)))) := rfl
      _ = app [true, true, true] (app [false, false, false] (rep k [false, false, false, false]
            (app [false, false, false, false] (app [true, false, false, false] Lf)))) := by rw [r1]
      _ = app [true, true, true] (app [false, false, false] (rep (k + 1) [false, false, false, false]
            (app [true, false, false, false] Lf))) := by rw [r2]
      _ = _ := rfl
  rw [e] at h
  exact steps_congr trans (by omega) h

/-! ## The tick -/

/-- The left part of the tape at a tick start: `0^∞ … 0001^c-part … 000111`, written nearest first. -/
abbrev lpart (c : Nat) (top : List Bool) (Lf : Tape) : Tape :=
  app [true, true, true, false, false, false] (rep c [true, false, false, false] (app top Lf))

/-- One tick: `L = …0 1^c` becomes `…1 0^c`, `W = 1/<>… 0 …` becomes `0/<>… 1 …`. -/
theorem tick (c : Nat) (ts : List Tok) (Lf R : Tape) :
    steps (42 + 18 * c + (wcost ts - 9))
      ⟨lpart c [false, false, false, false] Lf, cons true (wtape ts (app [true, false, true, false] R)), .A⟩ =
      some ⟨app [true, true, true, false, false, false] (rep c [false, false, false, false]
          (app [true, false, false, false] Lf)), cons true (ztape ts (app [true, true, true, true] R)), .A⟩ := by
  have hw : 9 ≤ wcost ts := by
    induction ts with
    | nil => simp [wcost]
    | cons a ts ih => cases a <;> simp only [wcost, tcost] <;> omega
  have h0 : steps 1 ⟨lpart c [false, false, false, false] Lf, cons true (wtape ts (app [true, false, true, false] R)), .A⟩
      = some ⟨cons true (lpart c [false, false, false, false] Lf), wtape ts (app [true, false, true, false] R), .A⟩ := rfl
  have h1 := w_inc ts (lpart c [false, false, false, false] Lf) R
  cases c with
  | zero =>
    have h2 := l_pro (app [false, false, false, false] Lf) (ztape ts (app [true, true, true, true] R))
    have h3 := l_s0 Lf (ztape ts (app [true, true, true, true] R))
    have h := steps_seq trans (steps_seq trans (steps_seq trans h0 h1) h2) h3
    exact steps_congr trans (by omega) h
  | succ k =>
    have h2 := l_inc_succ k Lf (ztape ts (app [true, true, true, true] R))
    have h := steps_seq trans (steps_seq trans h0 h1) h2
    exact steps_congr trans (by omega) h

/-! ## The overflow tick -/

/-- The carry runs out of digits: the head goes to the left end, past `11`, and comes back (the moment
`C>0 1 0 1^(4j+1) 0 W` of the run is inside this segment). -/
theorem ov_1 (R : Tape) :
    steps 43 ⟨app [false, false, false, true, true] blank, app [true, false, true, true, true] R, .C⟩ =
      some ⟨app [false, false, false, false, false, false, false, false, false, false, false, false, true, true] blank,
        R, .E⟩ := rfl

/-- The same when `L` has no digit besides the fixed one. -/
theorem ov_0 (R : Tape) :
    steps 47 ⟨app [false, false, false, true, true] blank, app [true, false, true, false] R, .C⟩ =
      some ⟨app [true, true, true, false, false, false, false, false, false, false, true, true] blank,
        cons true R, .A⟩ := rfl

/-- The overflow tick: `L` is `c` one digits (then `11` and blank tape); after it `L` is `c + 1` zero digits. -/
theorem tick_overflow (c : Nat) (ts : List Tok) (R : Tape) :
    steps (42 + 18 * (c + 1) + (wcost ts - 9))
      ⟨lpart c [true, true] blank, cons true (wtape ts (app [true, false, true, false] R)), .A⟩ =
      some ⟨app [true, true, true, false, false, false] (rep (c + 1) [false, false, false, false]
          (app [true, true] blank)), cons true (ztape ts (app [true, true, true, true] R)), .A⟩ := by
  have hw : 9 ≤ wcost ts := by
    induction ts with
    | nil => simp [wcost]
    | cons a ts ih => cases a <;> simp only [wcost, tcost] <;> omega
  have h0 : steps 1 ⟨lpart c [true, true] blank, cons true (wtape ts (app [true, false, true, false] R)), .A⟩
      = some ⟨cons true (lpart c [true, true] blank), wtape ts (app [true, false, true, false] R), .A⟩ := rfl
  have h1 := w_inc ts (lpart c [true, true] blank) R
  cases c with
  | zero =>
    have h2 := l_pro (app [true, true] blank) (ztape ts (app [true, true, true, true] R))
    have h3 := ov_0 (ztape ts (app [true, true, true, true] R))
    have h := steps_seq trans (steps_seq trans (steps_seq trans h0 h1) h2) h3
    exact steps_congr trans (by omega) h
  | succ m =>
    have h2 := l_pro (rep (m + 1) [true, false, false, false] (app [true, true] blank))
      (ztape ts (app [true, true, true, true] R))
    have h3 := l_u1 (rep m [true, false, false, false] (app [true, true] blank))
      (ztape ts (app [true, true, true, true] R))
    have h4 := l_cross m (app [false, false, false] (app [true, true] blank))
      (app [true, true, false] (ztape ts (app [true, true, true, true] R)))
    rw [← rot3] at h4
    have h5 := ov_1 (rep m [true, true, true, true] (app [true, true, false] (ztape ts (app [true, true, true, true] R))))
    have h6 := l_e m (app [false, false, false, false, false, false, false, false, false, false, false, false, true, true]
      blank) (app [true, true, false] (ztape ts (app [true, true, true, true] R)))
    have h7 := l_s2 (rep m [false, false, false, false]
      (app [false, false, false, false, false, false, false, false, false, false, false, true, true] blank))
      (ztape ts (app [true, true, true, true] R))
    rw [← rot1] at h7
    have h := steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans
      (steps_seq trans (steps_seq trans h0 h1) h2) h3) h4) h5) h6) h7
    have e : app [true, true, true] (rep m [false, false, false, false]
        (app [false, false, false, false, false, false, false, false, false, false, false, true, true] blank)) =
        app [true, true, true, false, false, false] (rep (m + 1 + 1) [false, false, false, false]
          (app [true, true] blank)) := by
      have r1 : rep m [false, false, false, false] (app [false, false, false]
          (app [false, false, false, false] (app [false, false, false, false] (app [true, true] blank)))) =
          app [false, false, false] (rep m [false, false, false, false]
            (app [false, false, false, false] (app [false, false, false, false] (app [true, true] blank)))) :=
        (rep_rotate m [false, false, false] [false, false, false, false] [false, false, false, false] rfl _).symm
      have r2 := rep_app_comm m [false, false, false, false]
        (app [false, false, false, false] (app [true, true] blank))
      have r3 := rep_app_comm (m + 1) [false, false, false, false] (app [true, true] blank)
      calc app [true, true, true] (rep m [false, false, false, false]
            (app [false, false, false, false, false, false, false, false, false, false, false, true, true] blank))
          = app [true, true, true] (rep m [false, false, false, false] (app [false, false, false]
              (app [false, false, false, false] (app [false, false, false, false] (app [true, true] blank))))) := rfl
        _ = app [true, true, true] (app [false, false, false] (rep m [false, false, false, false]
              (app [false, false, false, false] (app [false, false, false, false] (app [true, true] blank))))) := by
            rw [r1]
        _ = app [true, true, true] (app [false, false, false] (rep (m + 1 + 1) [false, false, false, false]
              (app [true, true] blank))) := by rw [r2, r3]
        _ = _ := rfl
    rw [e] at h
    exact steps_congr trans (by omega) h

end H9074
