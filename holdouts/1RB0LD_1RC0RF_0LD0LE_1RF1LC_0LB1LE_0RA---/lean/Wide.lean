import Cycle

/-! # 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---: the first form of the odometer with digits of any width

The local sweep lemmas below are proved by symbolic runs (`tools/py/bbtools/symtm.py`); the inductions follow them.  Written by the folder's `py/wide.py`; do not edit by hand. -/

namespace H18251

open TM

/-- The carry at a digit 3 of width j, `011 (10)^(2j) 0`: with one copy of `010` on its left it becomes the digit 0 of the same width, `(10)^(2j) 1`, and two copies of `010`. -/
theorem passDx (j : Nat) (L R : Tape) :
    steps (4 * j + 11) ⟨cons true (cons false (cons false (rep (j) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))))), cons false (cons false (R)), .B⟩ = some ⟨cons true (cons false (L)), cons false (cons false (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R)))))))))), .B⟩ := by
  have hn : 6 + (0 + ((j) * 4 + (5))) = 4 * j + 11 := by omega
  have h0 : steps 6 ⟨cons true (cons false (cons false (rep (j) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))))), cons false (cons false (R)), .B⟩ = some ⟨cons true (rep (j) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (j) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ = some ⟨rep (j) [true, false, true, false] (cons true (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ := by
    simp only [steps_zero, show cons true (rep (j) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))) = rep (j) [true, false, true, false] (cons true (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))) from
      rep_rotate (j) [true] [false, true, false, true] [true, false, true, false] rfl (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [true, false, true, false] L, app [false] R, .C⟩ = some ⟨L, app [false] (app [true, false, true, false] R), .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false, true, false] L, (cons false (R)), .C⟩ = some ⟨L, (cons false (rep n [true, false, true, false] R)), .C⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((j) * 4) ⟨rep (j) [true, false, true, false] (cons true (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (cons true (cons false (L))))))), cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R))))), .C⟩ :=
    g2 (j) (cons true (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))) (cons false (cons true (cons false (R))))
  have h3 : steps 5 ⟨cons true (cons true (cons true (cons false (cons false (cons true (cons false (L))))))), cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R))))), .C⟩ = some ⟨cons true (cons false (L)), cons false (cons false (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R)))))))))), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- The window at a digit 1 of width j, `(10)^(2j) 0`: the head runs left through it, turns two copies of `010` into `0111` and turns right. -/
theorem turnBx (j : Nat) (L R : Tape) :
    steps (4 * j + 15) ⟨cons true (cons false (cons false (rep (j) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))))), cons false (cons false (R)), .B⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons false (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R)))))))), .F⟩ := by
  have hn : 6 + (0 + ((j) * 4 + (9))) = 4 * j + 15 := by omega
  have h0 : steps 6 ⟨cons true (cons false (cons false (rep (j) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))))), cons false (cons false (R)), .B⟩ = some ⟨cons true (rep (j) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (j) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ = some ⟨rep (j) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ := by
    simp only [steps_zero, show cons true (rep (j) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))) = rep (j) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))) from
      rep_rotate (j) [true] [false, true, false, true] [true, false, true, false] rfl (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [true, false, true, false] L, app [false] R, .C⟩ = some ⟨L, app [false] (app [true, false, true, false] R), .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false, true, false] L, (cons false (R)), .C⟩ = some ⟨L, (cons false (rep n [true, false, true, false] R)), .C⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((j) * 4) ⟨rep (j) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ = some ⟨cons true (cons false (cons true (cons false (cons false (cons true (cons false (L))))))), cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R))))), .C⟩ :=
    g2 (j) (cons true (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))) (cons false (cons true (cons false (R))))
  have h3 : steps 9 ⟨cons true (cons false (cons true (cons false (cons false (cons true (cons false (L))))))), cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R))))), .C⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons false (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R)))))))), .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- The carry at two digits 3 with nothing left between them (the block there has run out): they become one digit 0 of width i+j+1. -/
theorem passDD (i j : Nat) (L R : Tape) :
    steps (4 * i + 4 * j + 17) ⟨cons true (cons false (cons false (rep (j) [false, true, false, true] (cons true (cons true (cons false (cons false (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))))))))))), cons false (cons false (R)), .B⟩ = some ⟨cons true (cons false (L)), cons false (cons false (cons true (cons false (cons true (cons false (rep (i) [true, false, true, false] (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R))))))))))))))), .B⟩ := by
  have hn : 6 + (0 + ((j) * 4 + (6 + (0 + ((i) * 4 + (5)))))) = 4 * i + 4 * j + 17 := by omega
  have h0 : steps 6 ⟨cons true (cons false (cons false (rep (j) [false, true, false, true] (cons true (cons true (cons false (cons false (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))))))))))), cons false (cons false (R)), .B⟩ = some ⟨cons true (rep (j) [false, true, false, true] (cons true (cons true (cons false (cons false (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (j) [false, true, false, true] (cons true (cons true (cons false (cons false (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ = some ⟨rep (j) [true, false, true, false] (cons true (cons true (cons true (cons false (cons false (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ := by
    simp only [steps_zero, show cons true (rep (j) [false, true, false, true] (cons true (cons true (cons false (cons false (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))))))))) = rep (j) [true, false, true, false] (cons true (cons true (cons true (cons false (cons false (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))))))))) from
      rep_rotate (j) [true] [false, true, false, true] [true, false, true, false] rfl (cons true (cons true (cons false (cons false (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))))))))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [true, false, true, false] L, app [false] R, .C⟩ = some ⟨L, app [false] (app [true, false, true, false] R), .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false, true, false] L, (cons false (R)), .C⟩ = some ⟨L, (cons false (rep n [true, false, true, false] R)), .C⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((j) * 4) ⟨rep (j) [true, false, true, false] (cons true (cons true (cons true (cons false (cons false (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))))))), cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R))))), .C⟩ :=
    g2 (j) (cons true (cons true (cons true (cons false (cons false (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))))))))) (cons false (cons true (cons false (R))))
  have h3 : steps 6 ⟨cons true (cons true (cons true (cons false (cons false (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))))))), cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R))))), .C⟩ = some ⟨cons true (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))), cons false (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R))))))))), .C⟩ := rfl
  have h4 : steps 0 ⟨cons true (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))), cons false (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R))))))))), .C⟩ = some ⟨rep (i) [true, false, true, false] (cons true (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))), cons false (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R))))))))), .C⟩ := by
    simp only [steps_zero, show cons true (rep (i) [false, true, false, true] (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))) = rep (i) [true, false, true, false] (cons true (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))) from
      rep_rotate (i) [true] [false, true, false, true] [true, false, true, false] rfl (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))]
  have c5 : ∀ L R : Tape, steps 4 ⟨app [true, false, true, false] L, app [false] R, .C⟩ = some ⟨L, app [false] (app [true, false, true, false] R), .C⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false, true, false] L, (cons false (R)), .C⟩ = some ⟨L, (cons false (rep n [true, false, true, false] R)), .C⟩ := fun n => cross_l trans c5 n
  have h5 : steps ((i) * 4) ⟨rep (i) [true, false, true, false] (cons true (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))), cons false (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R))))))))), .C⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (cons true (cons false (L))))))), cons false (rep (i) [true, false, true, false] (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R)))))))))), .C⟩ :=
    g5 (i) (cons true (cons true (cons true (cons false (cons false (cons true (cons false (L)))))))) (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R)))))))))
  have h6 : steps 5 ⟨cons true (cons true (cons true (cons false (cons false (cons true (cons false (L))))))), cons false (rep (i) [true, false, true, false] (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R)))))))))), .C⟩ = some ⟨cons true (cons false (L)), cons false (cons false (cons true (cons false (cons true (cons false (rep (i) [true, false, true, false] (cons true (cons false (cons true (cons false (rep (j) [true, false, true, false] (cons false (cons true (cons false (R))))))))))))))), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- Going right, F passes `0101`. -/
theorem fw (L R : Tape) :
    steps (6) ⟨L, cons false (cons true (cons false (cons true (R)))), .F⟩ = some ⟨cons false (cons true (cons false (cons true (L)))), R, .F⟩ := by
  have hn : 6 = 6 := by omega
  have h0 : steps 6 ⟨L, cons false (cons true (cons false (cons true (R)))), .F⟩ = some ⟨cons false (cons true (cons false (cons true (L)))), R, .F⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The same after a 0. -/
theorem gw (L R : Tape) :
    steps (6) ⟨L, cons false (cons false (cons true (cons false (cons true (R))))), .F⟩ = some ⟨cons true (cons false (cons true (cons false (L)))), cons false (R), .F⟩ := by
  have hn : 6 = 6 := by omega
  have h0 : steps 6 ⟨L, cons false (cons false (cons true (cons false (cons true (R))))), .F⟩ = some ⟨cons true (cons false (cons true (cons false (L)))), cons false (R), .F⟩ := rfl
  exact steps_congr trans hn (h0)

/-! ## The first form with wide digits

A digit of width `e` has `e` extra copies of `(10)^2`: the digits 0, 1, 2, 3 are `(10)^(2e) 1`, `(10)^(2e) 0`,
`011 (10)^(2e) 1` and `011 (10)^(2e) 0`.  The width counts the blocks that ran out at this place.  It plays no part in
the counting: the blocks change exactly as in `Cycle.lean`, and `wide_jump` is `vis_jump` with widths. -/

/-- The carried part of the tape, left of the last block: an entry `(b, e)` is `(010)^(b+1) 011 (10)^(2e) 0`. -/
def DLx : List (Nat × Nat) → Tape → Tape
  | [], L => L
  | (b, e) :: es, L => DLx es (cons false (rep e [false, true, false, true] (cons true (cons true (cons false
      (rep (b + 1) [false, true, false] L))))))

/-- The carried part on the right of the window: `(010)^b (10)^(2e) 1 (010)^2` for each entry. -/
def RDx : List (Nat × Nat) → Tape → Tape
  | [], R => R
  | (b, e) :: es, R => rep b [false, true, false] (rep e [true, false, true, false]
      (cons true (rep 2 [false, true, false] (RDx es R))))

/-- The carried part after the trip, with the last block (`x + 1` copies before it). -/
def Finx : Nat → List (Nat × Nat) → Nat → Tape → Tape
  | k, [], x, L => rep (k + x + 1) [false, true, false] L
  | k, (b, e) :: es, x, L => Finx 2 es x (cons true (rep e [false, true, false, true] (rep (k + b) [false, true, false] L)))

theorem fw_many (e : Nat) : ∀ (L R : Tape),
    Reach ⟨L, rep e [false, true, false, true] R, .F⟩ ⟨rep e [false, true, false, true] L, R, .F⟩ := by
  induction e with
  | zero => intro L R; exact Reach.refl _
  | succ e ih =>
    intro L R
    have h1 := fw L (rep e [false, true, false, true] R)
    have h2 := ih (cons false (cons true (cons false (cons true L)))) R
    have h := rep_app_comm e [false, true, false, true] L
    simp only [app_cons, app_nil] at h
    rw [h] at h2
    exact (Reach.of_steps h1).trans h2

theorem gw_many (e : Nat) : ∀ (L R : Tape),
    Reach ⟨L, cons false (rep e [false, true, false, true] R), .F⟩ ⟨rep e [true, false, true, false] L, cons false R, .F⟩ := by
  induction e with
  | zero => intro L R; exact Reach.refl _
  | succ e ih =>
    intro L R
    have h1 := gw L (rep e [false, true, false, true] R)
    have h2 := ih (cons true (cons false (cons true (cons false L)))) R
    have h := rep_app_comm e [true, false, true, false] L
    simp only [app_cons, app_nil] at h
    rw [h] at h2
    exact (Reach.of_steps h1).trans h2

/-- Going right, F passes a digit 0 of any width. -/
theorem digx (e : Nat) (L R : Tape) :
    Reach ⟨L, cons false (rep e [true, false, true, false] (cons true R)), .F⟩
      ⟨cons true (rep e [false, true, false, true] L), cons false R, .F⟩ := by
  have r : cons false (rep e [true, false, true, false] (cons true R))
      = rep e [false, true, false, true] (cons false (cons true R)) :=
    rep_rotate e [false] [true, false, true, false] [false, true, false, true] rfl (cons true R)
  rw [r]
  exact (fw_many e L _).trans (Reach.of_steps (rrdig (rep e [false, true, false, true] L) R))

theorem descendx (es : List (Nat × Nat)) : ∀ (L R : Tape),
    Reach ⟨cons true (cons false (DLx es L)), cons false (cons false R), .B⟩
      ⟨cons true (cons false L), cons false (cons false (RDx es R)), .B⟩ := by
  induction es with
  | nil => intro L R; exact Reach.refl _
  | cons p es ih =>
    intro L R
    obtain ⟨b, e⟩ := p
    have h0 := ih (cons false (rep e [false, true, false, true] (cons true (cons true (cons false
      (rep (b + 1) [false, true, false] L)))))) R
    have h1 := passDx e (rep b [false, true, false] L) (RDx es R)
    have r := rep_app_comm e [true, false, true, false] (cons false (cons true (cons false (RDx es R))))
    simp only [app_cons, app_nil] at r
    have r' : cons true (cons false (cons true (cons false (rep e [true, false, true, false]
        (cons false (cons true (cons false (RDx es R))))))))
        = rep e [true, false, true, false] (cons true (rep 2 [false, true, false] (RDx es R))) := r.symm
    rw [r'] at h1
    have h2 := zig b L (rep e [true, false, true, false] (cons true (rep 2 [false, true, false] (RDx es R))))
    exact h0.trans ((Reach.of_steps h1).trans (Reach.of_steps h2))

theorem ascendx (x : Nat) (es : List (Nat × Nat)) : ∀ (k : Nat) (L : Tape),
    Reach ⟨L, cons false (rep k [false, true, false] (RDx es (rep x [false, true, false] (cons false (cons true blank))))), .F⟩
      ⟨Finx k es x L, blank, .F⟩ := by
  induction es with
  | nil => intro k L; exact ascend x [] k L
  | cons p es ih =>
    intro k L
    obtain ⟨b, e⟩ := p
    have r : ∀ T : Tape, cons false (rep k [false, true, false] (rep b [false, true, false] T))
        = rep (k + b) [false, false, true] (cons false T) := by
      intro T
      rw [← rep_add, rot3]
    let S : Tape := rep 2 [false, true, false] (RDx es (rep x [false, true, false] (cons false (cons true blank))))
    have h1 := rr (k + b) L (cons false (rep e [true, false, true, false] (cons true S)))
    rw [← r] at h1
    exact (Reach.of_steps h1).trans ((digx e (rep (k + b) [false, true, false] L) S).trans (ih 2 _))

theorem to_digitx (es : List (Nat × Nat)) (x : Nat) (L : Tape) :
    Reach ⟨rep (x + 1) [false, true, false] (DLx es L), blank, .F⟩
      ⟨cons true (cons false L),
        cons false (cons false (RDx es (rep x [false, true, false] (cons false (cons true blank))))), .B⟩ :=
  (to_digit [] x (DLx es L)).trans (descendx es L _)

/-- A trip that steps a digit 0 or 2 of any width: its last cell 1 becomes 0. -/
theorem tripx_A (es : List (Nat × Nat)) (x : Nat) (L : Tape) :
    Reach ⟨rep (x + 1) [false, true, false] (DLx es (cons true L)), blank, .F⟩
      ⟨Finx 1 es x (cons false L), blank, .F⟩ :=
  (to_digitx es x (cons true L)).trans ((Reach.of_steps (turnA L _)).trans (ascendx x es 1 (cons false L)))

/-- A trip that steps a digit 1 of width `e`: the drain. -/
theorem tripx_B (es : List (Nat × Nat)) (x e : Nat) (L : Tape) :
    Reach ⟨rep (x + 1) [false, true, false] (DLx es (cons false (rep e [false, true, false, true]
        (rep 2 [false, true, false] L)))), blank, .F⟩
      ⟨Finx 2 es x (cons true (rep e [false, true, false, true] (cons true (cons true (cons false L))))), blank, .F⟩ := by
  have h1 := to_digitx es x (cons false (rep e [false, true, false, true] (rep 2 [false, true, false] L)))
  have h2 := turnBx e L (RDx es (rep x [false, true, false] (cons false (cons true blank))))
  have q := rep_rotate e [false, true, false] [true, false, true, false] [false, true, false, true] rfl
    (cons false (cons true (cons false (RDx es (rep x [false, true, false] (cons false (cons true blank)))))))
  simp only [app_cons, app_nil] at q
  rw [q] at h2
  have h3 := gw_many e (cons true (cons true (cons true (cons false L))))
    (rep 2 [false, true, false] (RDx es (rep x [false, true, false] (cons false (cons true blank)))))
  have r : rep e [true, false, true, false] (cons true (cons true (cons true (cons false L))))
      = cons true (rep e [false, true, false, true] (cons true (cons true (cons false L)))) :=
    (rep_rotate e [true] [false, true, false, true] [true, false, true, false] rfl _).symm
  rw [r] at h3
  exact h1.trans ((Reach.of_steps h2).trans (h3.trans (ascendx x es 2 _)))

/-! ### Counting trips -/

/-- A digit word of width `e`, nearest cell first, in front of the tape `L`. -/
def Wx : Nat → Nat → Tape → Tape
  | 0, e, L => cons true (rep e [false, true, false, true] L)
  | 1, e, L => cons false (rep e [false, true, false, true] L)
  | 2, e, L => cons true (rep e [false, true, false, true] (cons true (cons true (cons false L))))
  | _, e, L => cons false (rep e [false, true, false, true] (cons true (cons true (cons false L))))

/-- The lowest `k` digits `d i` of widths `w i`, each with its block of `s i` copies on the left. -/
def STx : Nat → (Nat → Nat) → (Nat → Nat) → (Nat → Nat) → Tape → Tape
  | 0, _, _, _, L => L
  | k + 1, d, w, s, L => STx k d w s (Wx (d (k + 1)) (w (k + 1)) (rep (s (k + 1)) [false, true, false] L))

def toX : Nat → (Nat → Nat) → (Nat → Nat) → List (Nat × Nat)
  | 0, _, _ => []
  | k + 1, w, g => (g (k + 1), w (k + 1)) :: toX k w g

theorem STx_three (k : Nat) (d w s g : Nat → Nat) (hd : ∀ i, i < k → d (i + 1) = 3)
    (hs : ∀ i, i < k → s (i + 1) = g (i + 1) + 1) : ∀ L, STx k d w s L = DLx (toX k w g) L := by
  induction k with
  | zero => intro L; rfl
  | succ k ih =>
    intro L
    simp only [STx, toX, DLx]
    rw [hd k (by omega), hs k (by omega), ih (fun i h => hd i (by omega)) (fun i h => hs i (by omega))]
    rfl

theorem finx_form (x : Nat) (w g d s : Nat → Nat) : ∀ (k δ : Nat) (M : Tape),
    (∀ i, i < k → d (i + 1) = 0) → (∀ i, i < k → s (i + 1) = g (i + 1) + (if i + 1 = k then δ else 1) + 1) →
    (⟨Finx (δ + 1) (toX k w g) x M, blank, .F⟩ : Config) = RE (x + gain δ k) (STx k d w s M) := by
  intro k
  induction k with
  | zero =>
    intro δ M _ _
    show (⟨rep (δ + 1 + x + 1) _ _, blank, .F⟩ : Config) = ⟨rep (x + (δ + 1) + 1) _ _, blank, .F⟩
    rw [show δ + 1 + x + 1 = x + (δ + 1) + 1 by omega]
    rfl
  | succ k ih =>
    intro δ M hd hs
    have h0 := hs k (by omega)
    simp only [ite_true] at h0
    have h := ih 1 (cons true (rep (w (k + 1)) [false, true, false, true] (rep (δ + 1 + g (k + 1)) [false, true, false] M)))
      (fun i hi => hd i (by omega)) (fun i hi => by
        have := hs i (by omega)
        simp only [show ¬ (i + 1 = k + 1) by omega, ite_false] at this
        rw [this]; split <;> rfl)
    simp only [toX, Finx]
    rw [h]
    have hg : gain 1 k = gain δ (k + 1) := by cases k <;> rfl
    simp only [STx, hd k (by omega), h0, Wx]
    rw [hg, show g (k + 1) + δ + 1 = δ + 1 + g (k + 1) by omega]

/-- A number of trips, each one an instance of `tripx_A` or `tripx_B`. -/
inductive Tripsx : Nat → Config → Config → Prop
  | refl (c : Config) : Tripsx 0 c c
  | a (es : List (Nat × Nat)) (x : Nat) (L : Tape) :
      Tripsx 1 (RE x (DLx es (cons true L))) ⟨Finx 1 es x (cons false L), blank, .F⟩
  | b (es : List (Nat × Nat)) (x e : Nat) (L : Tape) :
      Tripsx 1 (RE x (DLx es (cons false (rep e [false, true, false, true] (rep 2 [false, true, false] L)))))
        ⟨Finx 2 es x (cons true (rep e [false, true, false, true] (cons true (cons true (cons false L))))), blank, .F⟩
  | trans {m n : Nat} {c₁ c₂ c₃ : Config} : Tripsx m c₁ c₂ → Tripsx n c₂ c₃ → Tripsx (m + n) c₁ c₃

theorem Tripsx.reach {n : Nat} {c c' : Config} (h : Tripsx n c c') : Reach c c' := by
  induction h with
  | refl c => exact Reach.refl c
  | a es x L => exact tripx_A es x L
  | b es x e L => exact tripx_B es x e L
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem Tripsx.congr {m n : Nat} {c₁ c₂ c₁' c₂' : Config} (h : Tripsx m c₁ c₂) (h1 : c₁ = c₁') (h2 : c₂ = c₂')
    (hn : m = n) : Tripsx n c₁' c₂' := by
  subst h1 h2 hn; exact h

/-- The right-end configuration when the lowest `k` digits, of widths `w`, show `t`; `sz` and `xl` as in
`Cycle.lean`. -/
def Visx (k : Nat) (w B : Nat → Nat) (X : Nat) (L : Tape) (t : Nat) : Config :=
  RE (xl X t) (STx k (dg t) w (sz B t) L)

/-- One trip, whatever the lowest `k` digits and their widths are, as long as they do not all show 3. -/
theorem visx_step (w B : Nat → Nat) (X t : Nat) : ∀ (k : Nat) (L : Tape), t % 4 ^ k + 1 < 4 ^ k →
    Room k B t → Room k B (t + 1) → Tripsx 1 (Visx k w B X L t) (Visx k w B X L (t + 1)) := by
  intro k
  induction k with
  | zero => intro L h; simp at h
  | succ k ih =>
    intro L h r0 r1
    by_cases hc : t % 4 ^ k + 1 < 4 ^ k
    · have hd := div_same t k hc
      have h1 := ih (Wx (dg t (k + 1)) (w (k + 1)) (rep (sz B t (k + 1)) [false, true, false] L)) hc
        (fun i hi => r0 i (by omega)) (fun i hi => r1 i (by omega))
      refine h1.congr rfl ?_ rfl
      have e1 : dg (t + 1) (k + 1) = dg t (k + 1) := by simp only [dg, hd]
      have e2 : sz B (t + 1) (k + 1) = sz B t (k + 1) := by simp only [sz, up, dr, div_succ, hd]
      simp only [Visx, STx, e1, e2]
    · have hc : t % 4 ^ k + 1 = 4 ^ k := by
        have := Nat.mod_lt t (p4 k)
        omega
      have hq := step_digit t k h hc
      have hd := div_carry t k hc
      have R0 := r0 k (by omega)
      have R1 := r1 k (by omega)
      let g : Nat → Nat := fun i => sz B t i - 1
      let δ : Nat := if t / 4 ^ k % 4 = 1 then 1 else 0
      have low0 : ∀ T, STx k (dg t) w (sz B t) T = DLx (toX k w g) T :=
        STx_three k _ w _ g (fun i hi => carry_digit t k i hc hi) (fun i hi => by
          have := r0 i (by omega)
          show sz B t (i + 1) = sz B t (i + 1) - 1 + 1
          simp only [sz]; omega)
      have low1 : ∀ T, (⟨Finx (δ + 1) (toX k w g) (xl X t) T, blank, .F⟩ : Config)
          = RE (xl X (t + 1)) (STx k (dg (t + 1)) w (sz B (t + 1)) T) := by
        intro T
        rw [xl_step X t k hc hq]
        exact finx_form (xl X t) w g _ _ k δ T (fun i hi => by
          have a := carry_digit t k i hc hi
          have b := div_carry t i (carry_all t k hc i (by omega))
          simp only [dg, b]; omega) (fun i hi => by
          have a := carry_digit t k i hc hi
          have b := div_carry t i (carry_all t k hc i (by omega))
          have b' := div_carry t (i + 1) (carry_all t k hc (i + 1) (by omega))
          have R := r0 i (by omega)
          have R' := r1 i (by omega)
          show sz B (t + 1) (i + 1) = sz B t (i + 1) - 1 + (if i + 1 = k then δ else 1) + 1
          by_cases hik : i + 1 = k
          · subst hik
            simp only [ite_true, δ]
            simp only [sz, up, dr, div_succ t (i + 1), div_succ (t + 1) (i + 1), b, b'] at *
            split <;> omega
          · have a' := carry_digit t k (i + 1) hc (by omega)
            simp only [hik, ite_false]
            simp only [sz, up, dr, div_succ t (i + 1), div_succ (t + 1) (i + 1), b, b'] at *
            omega)
      have hq3 : t / 4 ^ k % 4 = 0 ∨ t / 4 ^ k % 4 = 1 ∨ t / 4 ^ k % 4 = 2 := by omega
      simp only [up, dr, div_succ t (k + 1), div_succ (t + 1) (k + 1), div_succ t k, div_succ (t + 1) k, hd] at R0 R1
      simp only [Visx, STx]
      rw [low0, ← low1]
      rcases hq3 with q | q | q
      · have d0 : dg t (k + 1) = 0 := q
        have d1 : dg (t + 1) (k + 1) = 1 := by simp only [dg, hd]; omega
        have e2 : sz B (t + 1) (k + 1) = sz B t (k + 1) := by
          simp only [sz, up, dr, div_succ t (k + 1), div_succ (t + 1) (k + 1), div_succ t k, div_succ (t + 1) k, hd]
          omega
        have hδ : δ = 0 := by simp [δ, q]
        rw [d0, d1, e2, hδ]
        exact Tripsx.a (toX k w g) (xl X t) (rep (w (k + 1)) [false, true, false, true]
          (rep (sz B t (k + 1)) [false, true, false] L))
      · have d0 : dg t (k + 1) = 1 := q
        have d1 : dg (t + 1) (k + 1) = 2 := by simp only [dg, hd]; omega
        have e2 : sz B t (k + 1) = 2 + sz B (t + 1) (k + 1) := by
          simp only [sz, up, dr, div_succ t (k + 1), div_succ (t + 1) (k + 1), div_succ t k, div_succ (t + 1) k, hd]
          omega
        have hδ : δ = 1 := by simp [δ, q]
        rw [d0, d1, e2, hδ, rep_add]
        exact Tripsx.b (toX k w g) (xl X t) (w (k + 1)) (rep (sz B (t + 1) (k + 1)) [false, true, false] L)
      · have d0 : dg t (k + 1) = 2 := q
        have d1 : dg (t + 1) (k + 1) = 3 := by simp only [dg, hd]; omega
        have e2 : sz B (t + 1) (k + 1) = sz B t (k + 1) := by
          simp only [sz, up, dr, div_succ t (k + 1), div_succ (t + 1) (k + 1), div_succ t k, div_succ (t + 1) k, hd]
          omega
        have hδ : δ = 0 := by simp [δ, q]
        rw [d0, d1, e2, hδ]
        exact Tripsx.a (toX k w g) (xl X t) (rep (w (k + 1)) [false, true, false, true]
          (cons true (cons true (cons false (rep (sz B t (k + 1)) [false, true, false] L)))))

/-- **The jump for the first form, digits of any width.**  With `t` on the lowest `k` digits and `t + n` still in the
same cycle, exactly `n` trips lead to `t + n`, if the blocks as they are at the start outlast all drains to the end. -/
theorem wide_jump (k : Nat) (w B : Nat → Nat) (X : Nat) (L : Tape) (t : Nat) : ∀ n, t % 4 ^ k + n < 4 ^ k →
    (∀ i, i < k → 2 * dr (t + n) i + 1 ≤ B (i + 1) + up t i) → Tripsx n (Visx k w B X L t) (Visx k w B X L (t + n)) := by
  intro n
  induction n with
  | zero => intro _ _; exact Tripsx.refl _
  | succ n ih =>
    intro h hr
    have room : ∀ m, m ≤ n + 1 → Room k B (t + m) := fun m hm i hi => by
      have a := dr_mono i (t + m) (t + (n + 1)) (by omega)
      have b := up_mono i t (t + m) (by omega)
      have c := hr i hi
      omega
    have h1 := ih (by omega) (fun i hi => by
      have a := dr_mono i (t + n) (t + (n + 1)) (by omega)
      have c := hr i hi
      omega)
    have h2 := visx_step w B X (t + n) k L (by rw [mod_add_lt t n k (by omega)]; omega) (room n (by omega))
      (room (n + 1) (by omega))
    exact h1.trans h2

/-! ## Where a block runs out

The blocks lose two copies at a time, so an inner block ends with one copy or with none.

* One copy left between the digits 2 and 1: `runout_read` says that this tape is, cell for cell, a digit 3 of width
  `e₁ + e₂ + 1`.  With the digit 0 on its left it is a digit 1 (`runout_read0`).  Nothing special happens.
* No copy left between two digits 3: the next carry turns the two into one digit 0 of width `e₁ + e₂ + 1` (`passDD`).

So a block that runs out makes one wide digit of its two neighbours, and the trips go on.  `tripd_A` and `tripd_B` are
the trips with such pairs in the carried part; the result is the same as with a single wide digit. -/

theorem rep4_add (a b : Nat) (L : Tape) : rep a [false, true, false, true] (cons false (cons true (cons false (cons true
    (rep b [false, true, false, true] L))))) = rep (b + a + 1) [false, true, false, true] L := by
  rw [show b + a + 1 = a + (1 + b) by omega, rep_add, rep_add]; rfl

theorem runout_read (e₁ e₂ : Nat) (L : Tape) :
    Wx 1 e₂ (rep 1 [false, true, false] (Wx 2 e₁ L)) = Wx 3 (e₁ + e₂ + 1) L :=
  congrArg (cons false) (rep4_add e₂ e₁ (cons true (cons true (cons false L))))

theorem runout_read0 (e₁ e₂ : Nat) (L : Tape) :
    Wx 1 e₂ (rep 1 [false, true, false] (Wx 0 e₁ L)) = Wx 1 (e₁ + e₂ + 1) L :=
  congrArg (cons false) (rep4_add e₂ e₁ L)

/-- A carried entry: a block of `b + 1` copies and a digit 3 of width `e`, or (with `some i`) a digit 3 of width `i`
and one of width `e` directly behind it. -/
def DLd : List (Nat × Nat × Option Nat) → Tape → Tape
  | [], L => L
  | (b, e, none) :: es, L => DLd es (cons false (rep e [false, true, false, true] (cons true (cons true (cons false
      (rep (b + 1) [false, true, false] L))))))
  | (b, e, some i) :: es, L => DLd es (cons false (rep e [false, true, false, true] (cons true (cons true (cons false
      (cons false (rep i [false, true, false, true] (cons true (cons true (cons false
        (rep (b + 1) [false, true, false] L)))))))))))

/-- The digit an entry becomes: its block and its width. -/
def flat : Nat × Nat × Option Nat → Nat × Nat
  | (b, e, none) => (b, e)
  | (b, e, some i) => (b, i + 1 + e)

theorem descendd (es : List (Nat × Nat × Option Nat)) : ∀ (L R : Tape),
    Reach ⟨cons true (cons false (DLd es L)), cons false (cons false R), .B⟩
      ⟨cons true (cons false L), cons false (cons false (RDx (es.map flat) R)), .B⟩ := by
  induction es with
  | nil => intro L R; exact Reach.refl _
  | cons p es ih =>
    intro L R
    obtain ⟨b, e, o⟩ := p
    let S : Tape := RDx (es.map flat) R
    have r : ∀ e, cons true (cons false (cons true (cons false (rep e [true, false, true, false]
        (cons false (cons true (cons false S))))))) = rep e [true, false, true, false] (cons true (rep 2 [false, true, false] S)) := by
      intro e
      have r := rep_app_comm e [true, false, true, false] (cons false (cons true (cons false S)))
      simp only [app_cons, app_nil] at r
      exact r.symm
    cases o with
    | none =>
      have h0 := ih (cons false (rep e [false, true, false, true] (cons true (cons true (cons false
        (rep (b + 1) [false, true, false] L)))))) R
      have h1 := passDx e (rep b [false, true, false] L) S
      rw [r] at h1
      have h2 := zig b L (rep e [true, false, true, false] (cons true (rep 2 [false, true, false] S)))
      exact h0.trans ((Reach.of_steps h1).trans (Reach.of_steps h2))
    | some i =>
      have h0 := ih (cons false (rep e [false, true, false, true] (cons true (cons true (cons false
        (cons false (rep i [false, true, false, true] (cons true (cons true (cons false
          (rep (b + 1) [false, true, false] L))))))))))) R
      have h1 := passDD i e (rep b [false, true, false] L) S
      have q : cons true (cons false (cons true (cons false (rep i [true, false, true, false]
          (rep e [true, false, true, false] (cons true (rep 2 [false, true, false] S)))))))
          = rep (i + 1 + e) [true, false, true, false] (cons true (rep 2 [false, true, false] S)) := by
        rw [show i + 1 + e = 1 + (i + e) by omega, rep_add, rep_add]; rfl
      rw [r, q] at h1
      have h2 := zig b L (rep (i + 1 + e) [true, false, true, false] (cons true (rep 2 [false, true, false] S)))
      exact h0.trans ((Reach.of_steps h1).trans (Reach.of_steps h2))

theorem to_digitd (es : List (Nat × Nat × Option Nat)) (x : Nat) (L : Tape) :
    Reach ⟨rep (x + 1) [false, true, false] (DLd es L), blank, .F⟩
      ⟨cons true (cons false L), cons false (cons false (RDx (es.map flat)
        (rep x [false, true, false] (cons false (cons true blank))))), .B⟩ :=
  (to_digit [] x (DLd es L)).trans (descendd es L _)

/-- `tripx_A` with run-out blocks in the carried part. -/
theorem tripd_A (es : List (Nat × Nat × Option Nat)) (x : Nat) (L : Tape) :
    Reach ⟨rep (x + 1) [false, true, false] (DLd es (cons true L)), blank, .F⟩
      ⟨Finx 1 (es.map flat) x (cons false L), blank, .F⟩ :=
  (to_digitd es x (cons true L)).trans ((Reach.of_steps (turnA L _)).trans (ascendx x _ 1 (cons false L)))

/-- `tripx_B` with run-out blocks in the carried part. -/
theorem tripd_B (es : List (Nat × Nat × Option Nat)) (x e : Nat) (L : Tape) :
    Reach ⟨rep (x + 1) [false, true, false] (DLd es (cons false (rep e [false, true, false, true]
        (rep 2 [false, true, false] L)))), blank, .F⟩
      ⟨Finx 2 (es.map flat) x (cons true (rep e [false, true, false, true] (cons true (cons true (cons false L))))),
        blank, .F⟩ := by
  have h1 := to_digitd es x (cons false (rep e [false, true, false, true] (rep 2 [false, true, false] L)))
  let S : Tape := RDx (es.map flat) (rep x [false, true, false] (cons false (cons true blank)))
  have h2 := turnBx e L S
  have q := rep_rotate e [false, true, false] [true, false, true, false] [false, true, false, true] rfl
    (cons false (cons true (cons false S)))
  simp only [app_cons, app_nil] at q
  rw [q] at h2
  have h3 := gw_many e (cons true (cons true (cons true (cons false L)))) (rep 2 [false, true, false] S)
  have r : rep e [true, false, true, false] (cons true (cons true (cons true (cons false L))))
      = cons true (rep e [false, true, false, true] (cons true (cons true (cons false L)))) :=
    (rep_rotate e [true] [false, true, false, true] [true, false, true, false] rfl _).symm
  rw [r] at h3
  exact h1.trans ((Reach.of_steps h2).trans (h3.trans (ascendx x _ 2 _)))

end H18251
