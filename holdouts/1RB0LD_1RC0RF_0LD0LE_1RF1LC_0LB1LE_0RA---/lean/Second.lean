import Machine

/-! # 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---: one trip of the base-4 odometer in its second form

The local sweep lemmas below are proved by symbolic runs (`tools/py/bbtools/symtm.py`); the induction over the carry chain follows them.  Written by the folder's `py/second.py`; do not edit by hand. -/

namespace H18251

open TM

/-- The turn at the right end: the tail `1 0` becomes the window `1 1 C> 0 0` and a tail `1 0` on its right. -/
theorem start2 (L : Tape) :
    steps (8) ⟨cons false (cons true (L)), blank, .F⟩ = some ⟨cons true (cons true (L)), cons false (cons false (cons true (cons false (blank)))), .C⟩ := by
  have hn : 8 = 8 := by omega
  have h0 : steps 8 ⟨cons false (cons true (L)), blank, .F⟩ = some ⟨cons true (cons true (L)), cons false (cons false (cons true (cons false (blank)))), .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going left, the window `1 1 C> 0 0` passes one copy of `100` in five steps. -/
theorem zig1 (L R : Tape) :
    steps (5) ⟨cons true (cons true (cons false (cons false (cons true (L))))), cons false (cons false (R)), .C⟩ = some ⟨cons true (cons true (L)), cons false (cons false (cons true (cons false (cons false (R))))), .C⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨cons true (cons true (cons false (cons false (cons true (L))))), cons false (cons false (R)), .C⟩ = some ⟨cons true (cons true (L)), cons false (cons false (cons true (cons false (cons false (R))))), .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The carry at a digit D of width 0: the window passes `1` and two copies of `100` on its left; behind it they are `1010` (digit A) and one copy of `100`. -/
theorem passD2 (L R : Tape) :
    steps (11) ⟨cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L))))))))), cons false (cons false (R)), .C⟩ = some ⟨cons true (cons true (L)), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (R))))))))), .C⟩ := by
  have hn : 11 = 11 := by omega
  have h0 : steps 11 ⟨cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L))))))))), cons false (cons false (R)), .C⟩ = some ⟨cons true (cons true (L)), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (R))))))))), .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The carry at a digit D of width j+1, `1110 (10)^(2j+1) 00`: with two copies of `100` on its left it becomes `(10)^(2j+4)` (digit A of the same width) and two copies of `100`. -/
theorem passDw (j : Nat) (L R : Tape) :
    steps (4 * j + 20) ⟨cons true (cons true (cons false (cons false (cons false (cons true (rep (j) [false, true, false, true] (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L))))))))))))))))), cons false (cons false (R)), .C⟩ = some ⟨cons true (cons true (L)), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (cons false (R))))))))))))))))), .C⟩ := by
  have hn : 5 + (0 + ((j) * 4 + (15))) = 4 * j + 20 := by omega
  have h0 : steps 5 ⟨cons true (cons true (cons false (cons false (cons false (cons true (rep (j) [false, true, false, true] (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L))))))))))))))))), cons false (cons false (R)), .C⟩ = some ⟨cons true (cons false (cons true (rep (j) [false, true, false, true] (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L)))))))))))))), cons false (cons false (cons true (cons false (cons false (R))))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons false (cons true (rep (j) [false, true, false, true] (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L)))))))))))))), cons false (cons false (cons true (cons false (cons false (R))))), .C⟩ = some ⟨rep (j) [true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L)))))))))))))), cons false (cons false (cons true (cons false (cons false (R))))), .C⟩ := by
    simp only [steps_zero, show cons true (cons false (cons true (rep (j) [false, true, false, true] (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L)))))))))))))) = rep (j) [true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L)))))))))))))) from
      rep_rotate (j) [true, false, true] [false, true, false, true] [true, false, true, false] rfl (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L)))))))))))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [true, false, true, false] L, app [false] R, .C⟩ = some ⟨L, app [false] (app [true, false, true, false] R), .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false, true, false] L, (cons false (R)), .C⟩ = some ⟨L, (cons false (rep n [true, false, true, false] R)), .C⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((j) * 4) ⟨rep (j) [true, false, true, false] (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L)))))))))))))), cons false (cons false (cons true (cons false (cons false (R))))), .C⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L))))))))))))), cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (cons false (R)))))), .C⟩ :=
    g2 (j) (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L)))))))))))))) (cons false (cons true (cons false (cons false (R)))))
  have h3 : steps 15 ⟨cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L))))))))))))), cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (cons false (R)))))), .C⟩ = some ⟨cons true (cons true (L)), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (cons false (R))))))))))))))))), .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- The window at `1010`: it becomes `100 0` and the head turns right, leaving one more copy of `100` behind. -/
theorem turnA2 (L R : Tape) :
    steps (5) ⟨cons true (cons true (cons false (cons true (cons false (cons true (L)))))), cons false (cons false (R)), .C⟩ = some ⟨cons false (cons false (cons true (L))), cons false (cons false (cons true (cons false (cons false (R))))), .F⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨cons true (cons true (cons false (cons true (cons false (cons true (L)))))), cons false (cons false (R)), .C⟩ = some ⟨cons false (cons false (cons true (L))), cons false (cons false (cons true (cons false (cons false (R))))), .F⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The window at a digit B of width j, `(10)^(2j+1) 00`: the head runs left through it, turns the copy of `100` on its left into `111` and turns right. -/
theorem turnBw (j : Nat) (L R : Tape) :
    steps (4 * j + 14) ⟨cons true (cons true (cons false (cons false (cons false (cons true (rep (j) [false, true, false, true] (cons false (cons false (cons true (L)))))))))), cons false (cons false (R)), .C⟩ = some ⟨cons true (cons true (cons true (L))), cons false (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (cons false (R))))))))), .F⟩ := by
  have hn : 5 + (0 + ((j) * 4 + (9))) = 4 * j + 14 := by omega
  have h0 : steps 5 ⟨cons true (cons true (cons false (cons false (cons false (cons true (rep (j) [false, true, false, true] (cons false (cons false (cons true (L)))))))))), cons false (cons false (R)), .C⟩ = some ⟨cons true (cons false (cons true (rep (j) [false, true, false, true] (cons false (cons false (cons true (L))))))), cons false (cons false (cons true (cons false (cons false (R))))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons false (cons true (rep (j) [false, true, false, true] (cons false (cons false (cons true (L))))))), cons false (cons false (cons true (cons false (cons false (R))))), .C⟩ = some ⟨rep (j) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (cons true (L))))))), cons false (cons false (cons true (cons false (cons false (R))))), .C⟩ := by
    simp only [steps_zero, show cons true (cons false (cons true (rep (j) [false, true, false, true] (cons false (cons false (cons true (L))))))) = rep (j) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (cons true (L))))))) from
      rep_rotate (j) [true, false, true] [false, true, false, true] [true, false, true, false] rfl (cons false (cons false (cons true (L))))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [true, false, true, false] L, app [false] R, .C⟩ = some ⟨L, app [false] (app [true, false, true, false] R), .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false, true, false] L, (cons false (R)), .C⟩ = some ⟨L, (cons false (rep n [true, false, true, false] R)), .C⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((j) * 4) ⟨rep (j) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (cons true (L))))))), cons false (cons false (cons true (cons false (cons false (R))))), .C⟩ = some ⟨cons true (cons false (cons true (cons false (cons false (cons true (L)))))), cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (cons false (R)))))), .C⟩ :=
    g2 (j) (cons true (cons false (cons true (cons false (cons false (cons true (L))))))) (cons false (cons true (cons false (cons false (R)))))
  have h3 : steps 9 ⟨cons true (cons false (cons true (cons false (cons false (cons true (L)))))), cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (cons false (R)))))), .C⟩ = some ⟨cons true (cons true (cons true (L))), cons false (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (cons false (R))))))))), .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- The window at `1110`: it becomes `1` and a copy of `100`, and the head turns right. -/
theorem turnC2 (L R : Tape) :
    steps (5) ⟨cons true (cons true (cons false (cons true (cons true (cons true (L)))))), cons false (cons false (R)), .C⟩ = some ⟨cons false (cons true (cons true (L))), cons false (cons false (cons true (cons false (cons false (R))))), .F⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨cons true (cons true (cons false (cons true (cons true (cons true (L)))))), cons false (cons false (R)), .C⟩ = some ⟨cons false (cons true (cons true (L))), cons false (cons false (cons true (cons false (cons false (R))))), .F⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going right, F shifts copies of `001` to `010`, three steps per copy. -/
theorem rr (n : Nat) (L R : Tape) :
    steps (3 * n) ⟨L, rep (n) [false, false, true] (R), .F⟩ = some ⟨rep (n) [false, true, false] (L), R, .F⟩ := by
  have hn : (n) * 3 = 3 * n := by omega
  have c0 : ∀ L R : Tape, steps 3 ⟨app [] L, app [false, false, true] R, .F⟩ = some ⟨app [] (app [false, true, false] L), R, .F⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨(L), rep n [false, false, true] R, .F⟩ = some ⟨(rep n [false, true, false] L), R, .F⟩ := fun n => cross_r trans c0 n
  have h0 : steps ((n) * 3) ⟨L, rep (n) [false, false, true] (R), .F⟩ = some ⟨rep (n) [false, true, false] (L), R, .F⟩ :=
    g0 (n) (L) (R)
  exact steps_congr trans hn (h0)

/-- Going right, F passes `1010`. -/
theorem f1 (L R : Tape) :
    steps (6) ⟨L, cons false (cons false (cons true (cons false (cons true (cons false (R)))))), .F⟩ = some ⟨cons true (cons false (cons true (cons false (L)))), cons false (cons false (R)), .F⟩ := by
  have hn : 6 = 6 := by omega
  have h0 : steps 6 ⟨L, cons false (cons false (cons true (cons false (cons true (cons false (R)))))), .F⟩ = some ⟨cons true (cons false (cons true (cons false (L)))), cons false (cons false (R)), .F⟩ := rfl
  exact steps_congr trans hn (h0)

/-! ## One trip of the odometer in its second form

After a block of the list has run out, the part of the list to its right is the same odometer in another phase
(README, "The second form").  At a visit of the head to the right end the tape is
`... (100)^Y₂ g₂ (100)^Y₁ g₁ (100)^Y₀ 1 0 F>` on blank tape: blocks of `100` and between them the digits of a base-4
counter.  A digit has a shape A, B, C or D and a width e:

    A = (10)^(2e+2)    B = (10)^(2e+1) 00    C = 1110 (10)^(2e) 100    D = 1110 (10)^(2e-1) 00 100   (D = 1 100 100 for e = 0)

One trip adds one to the counter.  Going left the head carries a window `1 1 C> 0 0` through the blocks; every digit
D it meets becomes the digit A of the same width (the carry: two copies leave the block on its left); the first
other digit is stepped and the head turns.  Going right nothing else changes, and the last block gains one copy.

* `trip2_A`: the window turns at `1010`.  This is A becoming B (any width), and C becoming D for width at least 1.
* `trip2_B`: B of any width becomes C; one copy leaves the block on its left.
* `trip2_C`: C of width 0 becomes D.

All three hold for any list of carried digits, of any widths, whose blocks have at least two copies.  Tapes on the
left of the head are written nearest cell first. -/

/-- `c` reaches `c'` in some number of steps. -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.of_steps {n : Nat} {c c' : Config} (h : steps n c = some c') : Reach c c' := ⟨n, h⟩

theorem Reach.refl (c : Config) : Reach c c := ⟨0, rfl⟩

theorem Reach.trans {c₁ c₂ c₃ : Config} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) : Reach c₁ c₃ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨a + b, TM.steps_seq H18251.trans ha hb⟩

/-- The carried part of the tape, left of the last block, in tape order (the last entry of the list is nearest to
the head).  An entry `(b, none)` is `(100)^(b+2) 1`: a block and a digit D of width 0.  An entry `(b, some j)` is
`(100)^(b+2) 1110 (10)^(2j+1) 00`: a block and a digit D of width `j + 1`. -/
def DL2 : List (Nat × Option Nat) → Tape → Tape
  | [], L => L
  | (b, none) :: es, L => DL2 es (cons true (rep (b + 2) [false, false, true] L))
  | (b, some j) :: es, L => DL2 es (cons false (cons false (cons false (cons true (rep j [false, true, false, true]
      (cons false (cons true (cons true (cons true (rep (b + 2) [false, false, true] L))))))))))

/-- What the carried part looks like on the right of the window: `(100)^b (10)^2 (100)^1` for an entry of width 0,
`(100)^b (10)^(2j+4) (100)^2` for an entry of width `j + 1`. -/
def RD2 : List (Nat × Option Nat) → Tape → Tape
  | [], R => R
  | (b, none) :: es, R => rep b [true, false, false] (rep 1 [true, false, true, false]
      (rep 1 [true, false, false] (RD2 es R)))
  | (b, some j) :: es, R => rep b [true, false, false] (rep j [true, false, true, false]
      (rep 2 [true, false, true, false] (rep 2 [true, false, false] (RD2 es R))))

/-- The carried part after the trip, as the head leaves it going right (`k` copies of `010` pending, last block of
`x` copies before the trip).  Read from the left, an entry is `(010)^(k+b)` and then `(0101)^1` or `(0101)^(j+2)`,
with `k` = 1 or 2 for the next entry; the end is `(010)^(k+x+1)`. -/
def Fin2 : Nat → List (Nat × Option Nat) → Nat → Tape → Tape
  | k, [], x, L => rep (k + x + 1) [false, true, false] L
  | k, (b, none) :: es, x, L => Fin2 1 es x (rep 1 [true, false, true, false] (rep (k + b) [false, true, false] L))
  | k, (b, some j) :: es, x, L => Fin2 2 es x (rep 2 [true, false, true, false] (rep j [true, false, true, false]
      (rep (k + b) [false, true, false] L)))

theorem rot00 (n : Nat) (T : Tape) :
    cons false (cons false (rep n [true, false, false] T)) = rep n [false, false, true] (cons false (cons false T)) :=
  rep_rotate n [false, false] [true, false, false] [false, false, true] rfl T

/-- The window passes `n` copies of `100`. -/
theorem zig2 (n : Nat) : ∀ (L R : Tape),
    Reach ⟨cons true (cons true (rep n [false, false, true] L)), cons false (cons false R), .C⟩
      ⟨cons true (cons true L), cons false (cons false (rep n [true, false, false] R)), .C⟩ := by
  induction n with
  | zero => intro L R; exact Reach.refl _
  | succ n ih =>
    intro L R
    have h1 := zig1 (rep n [false, false, true] L) R
    have h2 := ih L (cons true (cons false (cons false R)))
    have e := rep_app_comm n [true, false, false] R
    simp only [app_cons, app_nil] at e
    rw [e] at h2
    exact (Reach.of_steps h1).trans h2

/-- Going right, F passes `(1010)^j`. -/
theorem fpass (j : Nat) : ∀ (L R : Tape),
    Reach ⟨L, cons false (cons false (rep j [true, false, true, false] R)), .F⟩
      ⟨rep j [true, false, true, false] L, cons false (cons false R), .F⟩ := by
  induction j with
  | zero => intro L R; exact Reach.refl _
  | succ j ih =>
    intro L R
    have h1 := f1 L (rep j [true, false, true, false] R)
    have h2 := ih (cons true (cons false (cons true (cons false L)))) R
    have e := rep_app_comm j [true, false, true, false] L
    simp only [app_cons, app_nil] at e
    rw [e] at h2
    exact (Reach.of_steps h1).trans h2

/-- The way left: the window passes every carried digit. -/
theorem descend2 (es : List (Nat × Option Nat)) : ∀ (L R : Tape),
    Reach ⟨cons true (cons true (DL2 es L)), cons false (cons false R), .C⟩
      ⟨cons true (cons true L), cons false (cons false (RD2 es R)), .C⟩ := by
  induction es with
  | nil => intro L R; exact Reach.refl _
  | cons e es ih =>
    intro L R
    obtain ⟨b, w⟩ := e
    cases w with
    | none =>
      have h0 := ih (cons true (rep (b + 2) [false, false, true] L)) R
      have h1 := passD2 (rep b [false, false, true] L) (RD2 es R)
      have h2 := zig2 b L (rep 1 [true, false, true, false] (rep 1 [true, false, false] (RD2 es R)))
      exact h0.trans ((Reach.of_steps h1).trans h2)
    | some j =>
      have h0 := ih (cons false (cons false (cons false (cons true (rep j [false, true, false, true]
        (cons false (cons true (cons true (cons true (rep (b + 2) [false, false, true] L)))))))))) R
      have h1 := passDw j (rep b [false, false, true] L) (RD2 es R)
      have e := rep_rotate j [true, false, true, false, true, false, true, false, true, false]
        [true, false, true, false] [true, false, true, false] rfl (cons false (cons true (cons false (cons false (RD2 es R)))))
      simp only [app_cons, app_nil] at e
      rw [e] at h1
      have h2 := zig2 b L (rep j [true, false, true, false] (rep 2 [true, false, true, false]
        (rep 2 [true, false, false] (RD2 es R))))
      exact h0.trans ((Reach.of_steps h1).trans h2)

/-- The way right, to the right end. -/
theorem ascend2 (x : Nat) (es : List (Nat × Option Nat)) : ∀ (k : Nat) (L : Tape),
    Reach ⟨L, cons false (cons false (rep k [true, false, false]
        (RD2 es (rep x [true, false, false] (cons true (cons false blank)))))), .F⟩
      ⟨Fin2 k es x L, blank, .F⟩ := by
  induction es with
  | nil =>
    intro k L
    have e : cons false (cons false (rep k [true, false, false] (rep x [true, false, false] (cons true (cons false blank)))))
        = rep (k + x + 1) [false, false, true] blank := by
      rw [← rep_add, rot00, cons_false_blank]
      have h := rep_app_comm (k + x) [false, false, true] blank
      simp only [app_cons, app_nil] at h
      exact h
    have h := rr (k + x + 1) L blank
    rw [← e] at h
    exact Reach.of_steps h
  | cons e es ih =>
    intro k L
    obtain ⟨b, w⟩ := e
    have e0 : ∀ T : Tape, cons false (cons false (rep k [true, false, false] (rep b [true, false, false] T)))
        = rep (k + b) [false, false, true] (cons false (cons false T)) := by
      intro T
      rw [← rep_add, rot00]
    cases w with
    | none =>
      have h1 := rr (k + b) L (cons false (cons false (rep 1 [true, false, true, false] (rep 1 [true, false, false]
        (RD2 es (rep x [true, false, false] (cons true (cons false blank))))))))
      rw [← e0] at h1
      have h2 := fpass 1 (rep (k + b) [false, true, false] L) (rep 1 [true, false, false]
        (RD2 es (rep x [true, false, false] (cons true (cons false blank)))))
      exact (Reach.of_steps h1).trans (h2.trans (ih 1 _))
    | some j =>
      have h1 := rr (k + b) L (cons false (cons false (rep j [true, false, true, false]
        (rep 2 [true, false, true, false] (rep 2 [true, false, false]
          (RD2 es (rep x [true, false, false] (cons true (cons false blank)))))))))
      rw [← e0] at h1
      have h2 := fpass j (rep (k + b) [false, true, false] L) (rep 2 [true, false, true, false]
        (rep 2 [true, false, false] (RD2 es (rep x [true, false, false] (cons true (cons false blank))))))
      have h3 := fpass 2 (rep j [true, false, true, false] (rep (k + b) [false, true, false] L))
        (rep 2 [true, false, false] (RD2 es (rep x [true, false, false] (cons true (cons false blank)))))
      exact (Reach.of_steps h1).trans (h2.trans (h3.trans (ih 2 _)))

/-- From the right end to the first digit that is not carried. -/
theorem to_digit2 (es : List (Nat × Option Nat)) (x : Nat) (L : Tape) :
    Reach ⟨cons false (cons true (rep x [false, false, true] (DL2 es L))), blank, .F⟩
      ⟨cons true (cons true L),
        cons false (cons false (RD2 es (rep x [true, false, false] (cons true (cons false blank))))), .C⟩ := by
  have h1 := start2 (rep x [false, false, true] (DL2 es L))
  have h2 := zig2 x (DL2 es L) (cons true (cons false blank))
  have h3 := descend2 es L (rep x [true, false, false] (cons true (cons false blank)))
  exact (Reach.of_steps h1).trans (h2.trans h3)

/-- **A trip that turns at `1010`.**  From `L 1010 [carried part] (100)^x 1 0 F>` on blank tape the head comes back
to the right end with `L 100 [carried part after the trip] (010)^(x+2) F>` (`Fin2`), which read in copies of `100`
again ends `... (100)^(x+1) 1 0 F>` (`visit_form`).  With `L` ending in `(10)^(2e)` this is digit A of width `e`
becoming B (`(10)^(2e+1) 00`); with `L` ending in `1110 (10)^(2e-2)` and a copy of `100` right of the `1010` it is
digit C of width `e` becoming D. -/
theorem trip2_A (es : List (Nat × Option Nat)) (x : Nat) (L : Tape) :
    Reach ⟨cons false (cons true (rep x [false, false, true] (DL2 es (cons false (cons true (cons false (cons true L))))))),
        blank, .F⟩
      ⟨Fin2 1 es x (cons false (cons false (cons true L))), blank, .F⟩ := by
  have h1 := to_digit2 es x (cons false (cons true (cons false (cons true L))))
  have h2 := turnA2 L (RD2 es (rep x [true, false, false] (cons true (cons false blank))))
  have h3 := ascend2 x es 1 (cons false (cons false (cons true L)))
  exact h1.trans ((Reach.of_steps h2).trans h3)

/-- **A trip that steps a digit B of width `j`: the drain.**  From
`L 100 (10)^(2j+1) 00 [carried part] (100)^x 1 0 F>` the head comes back to the right end with
`L 111 (0101)^j [carried part after the trip, two copies pending] ...`: the copy of `100` left of the digit is gone
and `1110 (10)^(2j) 100` is the digit C of width `j`. -/
theorem trip2_B (es : List (Nat × Option Nat)) (x j : Nat) (L : Tape) :
    Reach ⟨cons false (cons true (rep x [false, false, true] (DL2 es (cons false (cons false (cons false (cons true
        (rep j [false, true, false, true] (cons false (cons false (cons true L))))))))))), blank, .F⟩
      ⟨Fin2 2 es x (rep j [true, false, true, false] (cons true (cons true (cons true L)))), blank, .F⟩ := by
  have h1 := to_digit2 es x (cons false (cons false (cons false (cons true
    (rep j [false, true, false, true] (cons false (cons false (cons true L))))))))
  have h2 := turnBw j L (RD2 es (rep x [true, false, false] (cons true (cons false blank))))
  have e := rep_rotate j [true, false] [true, false, true, false] [true, false, true, false] rfl
    (cons false (cons true (cons false (cons false (RD2 es (rep x [true, false, false] (cons true (cons false blank))))))))
  simp only [app_cons, app_nil] at e
  rw [e] at h2
  have h3 := fpass j (cons true (cons true (cons true L))) (rep 2 [true, false, false]
    (RD2 es (rep x [true, false, false] (cons true (cons false blank)))))
  have h4 := ascend2 x es 2 (rep j [true, false, true, false] (cons true (cons true (cons true L))))
  exact h1.trans ((Reach.of_steps h2).trans (h3.trans h4))

/-- **A trip that steps the digit C of width 0.**  From `L 1110 [carried part] (100)^x 1 0 F>` the head comes back to
the right end with `L 110 [carried part after the trip] ...`: the digit is now `1`, followed by one more copy of
`100`. -/
theorem trip2_C (es : List (Nat × Option Nat)) (x : Nat) (L : Tape) :
    Reach ⟨cons false (cons true (rep x [false, false, true] (DL2 es (cons false (cons true (cons true (cons true L))))))),
        blank, .F⟩
      ⟨Fin2 1 es x (cons false (cons true (cons true L))), blank, .F⟩ := by
  have h1 := to_digit2 es x (cons false (cons true (cons true (cons true L))))
  have h2 := turnC2 L (RD2 es (rep x [true, false, false] (cons true (cons false blank))))
  have h3 := ascend2 x es 1 (cons false (cons true (cons true L)))
  exact h1.trans ((Reach.of_steps h2).trans h3)

/-- Reading the result again in copies of `100`: `T 0 (010)^(n+1)` is `T 0 0 (100)^n 1 0`. -/
theorem visit_form (n : Nat) (T : Tape) :
    rep (n + 1) [false, true, false] (cons false T)
      = cons false (cons true (rep n [false, false, true] (cons false (cons false T)))) := by
  have h := rep_rotate n [false, true] [false, false, true] [false, true, false] rfl (cons false (cons false T))
  simp only [app_cons, app_nil] at h
  rw [h]
  have h2 := rep_app_comm n [false, true, false] (cons false T)
  simp only [app_cons, app_nil] at h2
  exact h2.symm

end H18251
