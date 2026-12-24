import Machine

/-! # 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC: the drain step of the list of counters

The local sweep lemmas below are proved by symbolic runs (`tools/py/bbtools/symtm.py`); the induction over the list follows them.  Written by the folder's `py/drain.py`; do not edit by hand. -/

namespace H103901

open TM

/-- Left end: the head rebuilds the first two cells and runs right over the wall `(10)^(a+2)`. -/
theorem p0 (a : Nat) (X : Tape) :
    steps (2 * a + 10) ⟨blank, cons true (rep (a + 2) [true, false] (X)), .C⟩ = some ⟨rep (a + 2) [false, true] (cons false (cons true (blank))), cons false (X), .C⟩ := by
  have hn : 6 + (0 + ((a + 2) * 2)) = 2 * a + 10 := by omega
  have h0 : steps 6 ⟨blank, cons true (rep (a + 2) [true, false] (X)), .C⟩ = some ⟨cons false (cons true (blank)), cons false (rep (a + 2) [true, false] (X)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (blank)), cons false (rep (a + 2) [true, false] (X)), .C⟩ = some ⟨cons false (cons true (blank)), rep (a + 2) [false, true] (cons false (X)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a + 2) [true, false] (X)) = rep (a + 2) [false, true] (cons false (X)) from
      rep_rotate (a + 2) [false] [true, false] [false, true] rfl (X)]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .C⟩ = some ⟨app [] (app [false, true] L), R, .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .C⟩ = some ⟨(rep n [false, true] L), R, .C⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((a + 2) * 2) ⟨cons false (cons true (blank)), rep (a + 2) [false, true] (cons false (X)), .C⟩ = some ⟨rep (a + 2) [false, true] (cons false (cons true (blank))), cons false (X), .C⟩ :=
    g2 (a + 2) (cons false (cons true (blank))) (cons false (X))
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- Going right past a separator 0 with a counter behind it: the separator and the counter's first `10` become `111`. -/
theorem rs (L Y : Tape) :
    steps (3) ⟨L, cons false (cons false (cons true (cons false (Y)))), .C⟩ = some ⟨cons true (cons true (cons true (L))), cons false (Y), .C⟩ := by
  have hn : 3 = 3 := by omega
  have h0 : steps 3 ⟨L, cons false (cons false (cons true (cons false (Y)))), .C⟩ = some ⟨cons true (cons true (cons true (L))), cons false (Y), .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going right, C crosses `(01)^b`. -/
theorem rx (b : Nat) (L Y : Tape) :
    steps (2 * b) ⟨L, rep (b) [false, true] (Y), .C⟩ = some ⟨rep (b) [false, true] (L), Y, .C⟩ := by
  have hn : (b) * 2 = 2 * b := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .C⟩ = some ⟨app [] (app [false, true] L), R, .C⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .C⟩ = some ⟨(rep n [false, true] L), R, .C⟩ := fun n => cross_r trans c0 n
  have h0 : steps ((b) * 2) ⟨L, rep (b) [false, true] (Y), .C⟩ = some ⟨rep (b) [false, true] (L), Y, .C⟩ :=
    g0 (b) (L) (Y)
  exact steps_congr trans hn (h0)

/-- The turn: at a separator 1 with a counter behind it, the head takes one `10` from that counter and turns back. -/
theorem tn (L Y : Tape) :
    steps (3) ⟨L, cons false (cons true (cons true (cons false (Y)))), .C⟩ = some ⟨cons true (L), cons false (cons true (cons false (Y))), .D⟩ := by
  have hn : 3 = 3 := by omega
  have h0 : steps 3 ⟨L, cons false (cons true (cons true (cons false (Y)))), .C⟩ = some ⟨cons true (L), cons false (cons true (cons false (Y))), .D⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going left after the turn, D crosses `(01)^d`. -/
theorem dx (d : Nat) (L Y : Tape) :
    steps (4 * d) ⟨rep (d) [true, false] (L), cons false (cons true (Y)), .D⟩ = some ⟨L, cons false (cons true (rep (d) [true, false] (Y))), .D⟩ := by
  have hn : (d) * 4 = 4 * d := by omega
  have c0 : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [false, true] R, .D⟩ = some ⟨L, app [false, true] (app [true, false] R), .D⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false] L, (cons false (cons true (R))), .D⟩ = some ⟨L, (cons false (cons true (rep n [true, false] R))), .D⟩ := fun n => cross_l trans c0 n
  have h0 : steps ((d) * 4) ⟨rep (d) [true, false] (L), cons false (cons true (Y)), .D⟩ = some ⟨L, cons false (cons true (rep (d) [true, false] (Y))), .D⟩ :=
    g0 (d) (L) (Y)
  exact steps_congr trans hn (h0)

/-- Going left, D meets the `111` left by the way out and hands over to A. -/
theorem da (L Y : Tape) :
    steps (5) ⟨cons true (cons true (cons true (cons true (L)))), cons false (cons true (Y)), .D⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons true (cons false (Y))))), .A⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨cons true (cons true (cons true (cons true (L)))), cons false (cons true (Y)), .D⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons true (cons false (Y))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going left, A crosses `(01)^b`. -/
theorem ax (b : Nat) (L Y : Tape) :
    steps (4 * b) ⟨rep (b) [true, false] (L), cons true (Y), .A⟩ = some ⟨L, cons true (rep (b) [false, true] (Y)), .A⟩ := by
  have hn : (b) * 4 = 4 * b := by omega
  have c0 : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [false, true] R), .A⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false] L, (cons true (R)), .A⟩ = some ⟨L, (cons true (rep n [false, true] R)), .A⟩ := fun n => cross_l trans c0 n
  have h0 : steps ((b) * 4) ⟨rep (b) [true, false] (L), cons true (Y), .A⟩ = some ⟨L, cons true (rep (b) [false, true] (Y)), .A⟩ :=
    g0 (b) (L) (Y)
  exact steps_congr trans hn (h0)

/-- Going left, A turns a `111` back into a separator 1. -/
theorem la (L Y : Tape) :
    steps (3) ⟨cons true (cons true (cons true (cons true (L)))), cons true (Y), .A⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons true (Y)))), .A⟩ := by
  have hn : 3 = 3 := by omega
  have h0 : steps 3 ⟨cons true (cons true (cons true (cons true (L)))), cons true (Y), .A⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons true (Y)))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Back at the left end: the wall has two more copies of `10`. -/
theorem pf (a : Nat) (Y : Tape) :
    steps (4 * a + 13) ⟨rep (a + 2) [true, false] (cons true (cons false (cons true (blank)))), cons true (cons false (Y)), .A⟩ = some ⟨blank, cons true (cons true (cons false (cons true (rep (a + 2) [false, true] (cons false (Y)))))), .C⟩ := by
  have hn : (a + 2) * 4 + (5) = 4 * a + 13 := by omega
  have c0 : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [false, true] R), .A⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false] L, (cons true (R)), .A⟩ = some ⟨L, (cons true (rep n [false, true] R)), .A⟩ := fun n => cross_l trans c0 n
  have h0 : steps ((a + 2) * 4) ⟨rep (a + 2) [true, false] (cons true (cons false (cons true (blank)))), cons true (cons false (Y)), .A⟩ = some ⟨cons true (cons false (cons true (blank))), cons true (rep (a + 2) [false, true] (cons false (Y))), .A⟩ :=
    g0 (a + 2) (cons true (cons false (cons true (blank)))) (cons false (Y))
  have h1 : steps 5 ⟨cons true (cons false (cons true (blank))), cons true (rep (a + 2) [false, true] (cons false (Y))), .A⟩ = some ⟨blank, cons true (cons true (cons false (cons true (rep (a + 2) [false, true] (cons false (Y)))))), .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (h1))

/-- The drain step when the first separator is already 1. -/
theorem b0 (a : Nat) (Y : Tape) :
    steps (6 * a + 28) ⟨blank, cons true (rep (a + 2) [true, false] (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨blank, cons true (cons true (cons false (cons true (cons false (rep (a + 2) [true, false] (cons false (Y))))))), .C⟩ := by
  have hn : 6 + (0 + ((a + 2) * 2 + (3 + (0 + ((a + 2) * 4 + (7)))))) = 6 * a + 28 := by omega
  have h0 : steps 6 ⟨blank, cons true (rep (a + 2) [true, false] (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨cons false (cons true (blank)), cons false (rep (a + 2) [true, false] (cons true (cons true (cons false (Y))))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (blank)), cons false (rep (a + 2) [true, false] (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨cons false (cons true (blank)), rep (a + 2) [false, true] (cons false (cons true (cons true (cons false (Y))))), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a + 2) [true, false] (cons true (cons true (cons false (Y))))) = rep (a + 2) [false, true] (cons false (cons true (cons true (cons false (Y))))) from
      rep_rotate (a + 2) [false] [true, false] [false, true] rfl (cons true (cons true (cons false (Y))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .C⟩ = some ⟨app [] (app [false, true] L), R, .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .C⟩ = some ⟨(rep n [false, true] L), R, .C⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((a + 2) * 2) ⟨cons false (cons true (blank)), rep (a + 2) [false, true] (cons false (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨rep (a + 2) [false, true] (cons false (cons true (blank))), cons false (cons true (cons true (cons false (Y)))), .C⟩ :=
    g2 (a + 2) (cons false (cons true (blank))) (cons false (cons true (cons true (cons false (Y)))))
  have h3 : steps 3 ⟨rep (a + 2) [false, true] (cons false (cons true (blank))), cons false (cons true (cons true (cons false (Y)))), .C⟩ = some ⟨cons true (rep (a + 2) [false, true] (cons false (cons true (blank)))), cons false (cons true (cons false (Y))), .D⟩ := rfl
  have h4 : steps 0 ⟨cons true (rep (a + 2) [false, true] (cons false (cons true (blank)))), cons false (cons true (cons false (Y))), .D⟩ = some ⟨rep (a + 2) [true, false] (cons true (cons false (cons true (blank)))), cons false (cons true (cons false (Y))), .D⟩ := by
    simp only [steps_zero, show cons true (rep (a + 2) [false, true] (cons false (cons true (blank)))) = rep (a + 2) [true, false] (cons true (cons false (cons true (blank)))) from
      rep_rotate (a + 2) [true] [false, true] [true, false] rfl (cons false (cons true (blank)))]
  have c5 : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [false, true] R, .D⟩ = some ⟨L, app [false, true] (app [true, false] R), .D⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false] L, (cons false (cons true (R))), .D⟩ = some ⟨L, (cons false (cons true (rep n [true, false] R))), .D⟩ := fun n => cross_l trans c5 n
  have h5 : steps ((a + 2) * 4) ⟨rep (a + 2) [true, false] (cons true (cons false (cons true (blank)))), cons false (cons true (cons false (Y))), .D⟩ = some ⟨cons true (cons false (cons true (blank))), cons false (cons true (rep (a + 2) [true, false] (cons false (Y)))), .D⟩ :=
    g5 (a + 2) (cons true (cons false (cons true (blank)))) (cons false (Y))
  have h6 : steps 7 ⟨cons true (cons false (cons true (blank))), cons false (cons true (rep (a + 2) [true, false] (cons false (Y)))), .D⟩ = some ⟨blank, cons true (cons true (cons false (cons true (cons false (rep (a + 2) [true, false] (cons false (Y))))))), .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- Four 0s and a 1 in front of C going right: B reads a 1 four steps later. -/
theorem halt5 (L Y : Tape) :
    steps (4) ⟨L, cons false (cons false (cons false (cons false (cons true (Y))))), .C⟩ = some ⟨cons true (cons false (cons true (cons true (L)))), cons true (Y), .B⟩ := by
  have hn : 4 = 4 := by omega
  have h0 : steps 4 ⟨L, cons false (cons false (cons false (cons false (cons true (Y))))), .C⟩ = some ⟨cons true (cons false (cons true (cons true (L)))), cons true (Y), .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Overflow, the turn at the right end: every separator was 0, the head runs onto blank tape, writes `110` two cells further and turns back in A. -/
theorem te (L : Tape) :
    steps (11) ⟨cons false (L), blank, .C⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (cons false (blank)))))), .A⟩ := by
  have hn : 11 = 11 := by omega
  have h0 : steps 11 ⟨cons false (L), blank, .C⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (cons false (blank)))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going left after the turn at the right end, A crosses `(01)^n`. -/
theorem zl (n : Nat) (L R : Tape) :
    steps (4 * n) ⟨rep (n) [true, false] (L), cons false (cons false (R)), .A⟩ = some ⟨L, cons false (cons false (rep (n) [true, false] (R))), .A⟩ := by
  have hn : (n) * 4 = 4 * n := by omega
  have c0 : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [false, false] R, .A⟩ = some ⟨L, app [false, false] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false] L, (cons false (cons false (R))), .A⟩ = some ⟨L, (cons false (cons false (rep n [true, false] R))), .A⟩ := fun n => cross_l trans c0 n
  have h0 : steps ((n) * 4) ⟨rep (n) [true, false] (L), cons false (cons false (R)), .A⟩ = some ⟨L, cons false (cons false (rep (n) [true, false] (R))), .A⟩ :=
    g0 (n) (L) (R)
  exact steps_congr trans hn (h0)

/-- Going left after the turn at the right end, A turns a `111` back into a separator 1. -/
theorem m3 (L R : Tape) :
    steps (7) ⟨cons true (cons true (cons true (cons true (cons false (L))))), cons false (cons false (R)), .A⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (cons true (cons false (R))))))), .A⟩ := by
  have hn : 7 = 7 := by omega
  have h0 : steps 7 ⟨cons true (cons true (cons true (cons true (cons false (L))))), cons false (cons false (R)), .A⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (cons true (cons false (R))))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Overflow, back at the left end: the head leaves `0100` in front of the old wall. -/
theorem le (R : Tape) :
    steps (10) ⟨cons true (blank), cons false (cons false (R)), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons false (cons true (cons false (R)))))), .C⟩ := by
  have hn : 10 = 10 := by omega
  have h0 : steps 10 ⟨cons true (blank), cons false (cons false (R)), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons false (cons true (cons false (R)))))), .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Overflow, the second half: a drain step from the short wall `0100`.  The old wall is now a counter behind a separator 1, and the first counter of the list has lost one copy. -/
theorem ph2 (n : Nat) (Y : Tape) :
    steps (6 * n + 18) ⟨blank, cons false (cons true (cons false (cons false (rep (n + 1) [true, false] (cons true (cons true (cons false (Y)))))))), .C⟩ = some ⟨blank, cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (n) [true, false] (cons false (Y)))))))))), .C⟩ := by
  have hn : 5 + (0 + ((n) * 2 + (3 + (0 + ((n) * 4 + (10)))))) = 6 * n + 18 := by omega
  have h0 : steps 5 ⟨blank, cons false (cons true (cons false (cons false (rep (n + 1) [true, false] (cons true (cons true (cons false (Y)))))))), .C⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (blank))))), cons false (rep (n) [true, false] (cons true (cons true (cons false (Y))))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons true (cons true (cons false (cons true (blank))))), cons false (rep (n) [true, false] (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (blank))))), rep (n) [false, true] (cons false (cons true (cons true (cons false (Y))))), .C⟩ := by
    simp only [steps_zero, show cons false (rep (n) [true, false] (cons true (cons true (cons false (Y))))) = rep (n) [false, true] (cons false (cons true (cons true (cons false (Y))))) from
      rep_rotate (n) [false] [true, false] [false, true] rfl (cons true (cons true (cons false (Y))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .C⟩ = some ⟨app [] (app [false, true] L), R, .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .C⟩ = some ⟨(rep n [false, true] L), R, .C⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((n) * 2) ⟨cons true (cons true (cons true (cons false (cons true (blank))))), rep (n) [false, true] (cons false (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨rep (n) [false, true] (cons true (cons true (cons true (cons false (cons true (blank)))))), cons false (cons true (cons true (cons false (Y)))), .C⟩ :=
    g2 (n) (cons true (cons true (cons true (cons false (cons true (blank)))))) (cons false (cons true (cons true (cons false (Y)))))
  have h3 : steps 3 ⟨rep (n) [false, true] (cons true (cons true (cons true (cons false (cons true (blank)))))), cons false (cons true (cons true (cons false (Y)))), .C⟩ = some ⟨cons true (rep (n) [false, true] (cons true (cons true (cons true (cons false (cons true (blank))))))), cons false (cons true (cons false (Y))), .D⟩ := rfl
  have h4 : steps 0 ⟨cons true (rep (n) [false, true] (cons true (cons true (cons true (cons false (cons true (blank))))))), cons false (cons true (cons false (Y))), .D⟩ = some ⟨rep (n) [true, false] (cons true (cons true (cons true (cons true (cons false (cons true (blank))))))), cons false (cons true (cons false (Y))), .D⟩ := by
    simp only [steps_zero, show cons true (rep (n) [false, true] (cons true (cons true (cons true (cons false (cons true (blank))))))) = rep (n) [true, false] (cons true (cons true (cons true (cons true (cons false (cons true (blank))))))) from
      rep_rotate (n) [true] [false, true] [true, false] rfl (cons true (cons true (cons true (cons false (cons true (blank))))))]
  have c5 : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [false, true] R, .D⟩ = some ⟨L, app [false, true] (app [true, false] R), .D⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false] L, (cons false (cons true (R))), .D⟩ = some ⟨L, (cons false (cons true (rep n [true, false] R))), .D⟩ := fun n => cross_l trans c5 n
  have h5 : steps ((n) * 4) ⟨rep (n) [true, false] (cons true (cons true (cons true (cons true (cons false (cons true (blank))))))), cons false (cons true (cons false (Y))), .D⟩ = some ⟨cons true (cons true (cons true (cons true (cons false (cons true (blank)))))), cons false (cons true (rep (n) [true, false] (cons false (Y)))), .D⟩ :=
    g5 (n) (cons true (cons true (cons true (cons true (cons false (cons true (blank))))))) (cons false (Y))
  have h6 : steps 10 ⟨cons true (cons true (cons true (cons true (cons false (cons true (blank)))))), cons false (cons true (rep (n) [true, false] (cons false (Y)))), .D⟩ = some ⟨blank, cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (n) [true, false] (cons false (Y)))))))))), .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- Merge, the turn: an empty counter behind a separator 0, then a separator 1 with a counter behind it.  The head closes the gap and turns back. -/
theorem tm (L Y : Tape) :
    steps (7) ⟨cons false (L), cons false (cons false (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons true (cons false (Y)))))), .D⟩ := by
  have hn : 7 = 7 := by omega
  have h0 : steps 7 ⟨cons false (L), cons false (cons false (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons true (cons false (Y)))))), .D⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going right onto an empty counter behind a separator 0 with another separator 0 after it: the head marks the gap with `11` and goes on. -/
theorem g0 (L Y : Tape) :
    steps (4) ⟨L, cons false (cons false (cons false (cons true (cons false (Y))))), .C⟩ = some ⟨cons true (cons true (L)), cons false (cons true (cons false (Y))), .C⟩ := by
  have hn : 4 = 4 := by omega
  have h0 : steps 4 ⟨L, cons false (cons false (cons false (cons true (cons false (Y))))), .C⟩ = some ⟨cons true (cons true (L)), cons false (cons true (cons false (Y))), .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Merge-overflow: coming back from the right end, the head meets the `11` of the gap and closes it. -/
theorem gA (L Y : Tape) :
    steps (6) ⟨cons true (cons true (cons true (cons false (L)))), cons false (cons false (Y)), .A⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons true (cons false (Y)))))), .D⟩ := by
  have hn : 6 = 6 := by omega
  have h0 : steps 6 ⟨cons true (cons true (cons true (cons false (L)))), cons false (cons false (Y)), .A⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons true (cons false (Y)))))), .D⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Rebuild, the bounce at the gap: coming back in A, the head takes two copies of `10` from the counter left of the gap and leaves them behind a separator 1. -/
theorem gB (L Y : Tape) :
    steps (18) ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))), cons true (Y), .A⟩ = some ⟨cons true (L), cons false (cons false (cons true (cons true (cons false (cons true (cons false (Y))))))), .A⟩ := by
  have hn : 18 = 18 := by omega
  have h0 : steps 18 ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))), cons true (Y), .A⟩ = some ⟨cons true (L), cons false (cons false (cons true (cons true (cons false (cons true (cons false (Y))))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Rebuild, the bounce at the gap when the turn was at the first counter after it. -/
theorem gD (L Y : Tape) :
    steps (20) ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))), cons false (cons true (Y)), .D⟩ = some ⟨cons true (L), cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons false (Y)))))))), .A⟩ := by
  have hn : 20 = 20 := by omega
  have h0 : steps 20 ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))), cons false (cons true (Y)), .D⟩ = some ⟨cons true (L), cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons false (Y)))))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The turn at the right end when the last counter has one copy. -/
theorem te1 (L : Tape) :
    steps (11) ⟨cons true (L), blank, .C⟩ = some ⟨L, cons true (cons false (cons true (cons true (cons false (cons false (blank)))))), .A⟩ := by
  have hn : 11 = 11 := by omega
  have h0 : steps 11 ⟨cons true (L), blank, .C⟩ = some ⟨L, cons true (cons false (cons true (cons true (cons false (cons false (blank)))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- D hands over to A. -/
theorem da2 (L Y : Tape) :
    steps (2) ⟨L, cons false (cons true (Y)), .D⟩ = some ⟨L, cons true (cons false (Y)), .A⟩ := by
  have hn : 2 = 2 := by omega
  have h0 : steps 2 ⟨L, cons false (cons true (Y)), .D⟩ = some ⟨L, cons true (cons false (Y)), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going left, D arrives at the left end of the wall. -/
theorem dW (Y : Tape) :
    steps (3) ⟨cons true (blank), cons false (cons true (Y)), .D⟩ = some ⟨blank, cons true (cons true (cons false (Y))), .C⟩ := by
  have hn : 3 = 3 := by omega
  have h0 : steps 3 ⟨cons true (blank), cons false (cons true (Y)), .D⟩ = some ⟨blank, cons true (cons true (cons false (Y))), .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Merge-overflow when the counter left of the gap has one copy: the head closes the gap across that counter. -/
theorem gA1 (L Y : Tape) :
    steps (9) ⟨cons true (cons true (cons true (cons true (cons true (cons true (cons false (L))))))), cons false (cons false (Y)), .A⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (Y))))))))), .D⟩ := by
  have hn : 9 = 9 := by omega
  have h0 : steps 9 ⟨cons true (cons true (cons true (cons true (cons true (cons true (cons false (L))))))), cons false (cons false (Y)), .A⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (Y))))))))), .D⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The merge turn when the counter left of the empty one has one copy. -/
theorem tm1 (L Y : Tape) :
    steps (10) ⟨cons true (cons true (cons true (cons false (L)))), cons false (cons false (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (Y))))))))), .D⟩ := by
  have hn : 10 = 10 := by omega
  have h0 : steps 10 ⟨cons true (cons true (cons true (cons false (L)))), cons false (cons false (cons true (cons true (cons false (Y))))), .C⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (Y))))))))), .D⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Rebuild, the bounce at the gap when the counter left of it has one copy: the head takes one copy from the counter before that one and leaves an empty counter behind a separator 0. -/
theorem gB1 (L Y : Tape) :
    steps (21) ⟨cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))), cons true (Y), .A⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (cons true (Y)))))))))), .A⟩ := by
  have hn : 21 = 21 := by omega
  have h0 : steps 21 ⟨cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))), cons true (Y), .A⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (cons true (Y)))))))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-! ## The list of counters

At a visit of the head to the left end the tape is `C> 1 (10)^a s₁ (10)^b₁ s₂ (10)^b₂ ...`: a wall `(10)^a` and a
list of counters `(10)^bᵢ`, each behind a separator `sᵢ` that is one cell, 0 or 1.  The separators are the digits of
a binary counter, lowest digit first.  One trip of the head subtracts one from it: the leading separators 0 become
1, the first separator 1 becomes 0 and its counter loses one copy of `10` (the drain), and the wall gains two.
`drain` proves this for any number of leading separators 0. -/

/-- `c` reaches `c'` in some number of steps. -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.of_steps {n : Nat} {c c' : Config} (h : steps n c = some c') : Reach c c' := ⟨n, h⟩

theorem Reach.refl (c : Config) : Reach c c := ⟨0, rfl⟩

theorem Reach.trans {c₁ c₂ c₃ : Config} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) : Reach c₁ c₃ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨a + b, TM.steps_seq H103901.trans ha hb⟩

/-- Counters behind separators 0: `0 (10)^(b+1)` for each `b` of the list, then `S`. -/
def Z : List Nat → Tape → Tape
  | [], S => S
  | b :: bs, S => cons false (rep (b + 1) [true, false] (Z bs S))

/-- Counters behind separators 1: `1 (10)^(b+1)` for each `b` of the list, then `S`. -/
def O : List Nat → Tape → Tape
  | [], S => S
  | b :: bs, S => cons true (rep (b + 1) [true, false] (O bs S))

/-- The left side of the head on the way out, after it has crossed the listed counters (nearest cell first):
each crossed counter is `111 (10)^b`. -/
def Lz : List Nat → Tape → Tape
  | [], L => L
  | b :: bs, L => Lz bs (rep b [false, true] (cons true (cons true (cons true L))))

/-- The right side of the head on the way back, after it has crossed the listed counters: each is `011 (01)^b`. -/
def Wz : List Nat → Tape → Tape
  | [], Y => Y
  | b :: bs, Y => cons false (cons true (cons true (rep b [false, true] (Wz bs Y))))

theorem Z_append (bs : List Nat) (d : Nat) (S : Tape) :
    Z (bs ++ [d]) S = Z bs (cons false (rep (d + 1) [true, false] S)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, Z, ih]

theorem O_append (bs : List Nat) (d : Nat) (S : Tape) :
    O (bs ++ [d]) S = O bs (cons true (rep (d + 1) [true, false] S)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, O, ih]

theorem rot_ft (n : Nat) (T : Tape) : cons false (rep n [true, false] T) = rep n [false, true] (cons false T) :=
  rep_rotate n [false] [true, false] [false, true] rfl T

theorem rot_tf (n : Nat) (T : Tape) : cons true (rep n [false, true] T) = rep n [true, false] (cons true T) :=
  rep_rotate n [true] [false, true] [true, false] rfl T

/-- The way back writes the counters behind separators 1. -/
theorem Wz_zero (bs : List Nat) (X : Tape) : Wz bs (cons false X) = cons false (O bs X) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [Wz, O, ih, ← rot_ft]
    rfl

/-- The way out: the head crosses every counter behind a separator 0. -/
theorem rpass (bs : List Nat) : ∀ (L S : Tape),
    Reach ⟨L, cons false (Z bs S), .C⟩ ⟨Lz bs L, cons false S, .C⟩ := by
  induction bs with
  | nil => intro L S; exact Reach.refl _
  | cons b bs ih =>
    intro L S
    have h1 := rs L (rep b [true, false] (Z bs S))
    have h2 := rx b (cons true (cons true (cons true L))) (cons false (Z bs S))
    rw [← rot_ft] at h2
    exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans (ih _ S))

/-- The way back: the head crosses every counter, leaving it behind a separator 1. -/
theorem lpass (bs : List Nat) : ∀ (L Y : Tape),
    Reach ⟨cons true (Lz bs L), cons true Y, .A⟩ ⟨cons true L, cons true (Wz bs Y), .A⟩ := by
  induction bs with
  | nil => intro L Y; exact Reach.refl _
  | cons b bs ih =>
    intro L Y
    have h0 := ih (rep b [false, true] (cons true (cons true (cons true L)))) Y
    have h1 := ax b (cons true (cons true (cons true (cons true L)))) (Wz bs Y)
    rw [← rot_tf] at h1
    have h2 := la L (rep b [false, true] (Wz bs Y))
    exact h0.trans ((Reach.of_steps h1).trans (Reach.of_steps h2))

theorem Lz_append (bs : List Nat) (d : Nat) : ∀ L : Tape,
    Lz (bs ++ [d]) L = rep d [false, true] (cons true (cons true (cons true (Lz bs L)))) := by
  induction bs with
  | nil => intro L; rfl
  | cons b bs ih => intro L; simp only [List.cons_append, Lz, ih]

/-- The turn at the first separator 1, and the way back across the counter in front of it. -/
theorem turn (d : Nat) (L Y : Tape) :
    Reach ⟨rep d [false, true] (cons true (cons true (cons true L))), cons false (cons true (cons true (cons false Y))), .C⟩
      ⟨cons true L, cons true (Wz [d] (cons false (cons false Y))), .A⟩ := by
  have h1 := tn (rep d [false, true] (cons true (cons true (cons true L)))) Y
  rw [rot_tf] at h1
  have h2 := dx d (cons true (cons true (cons true (cons true L)))) (cons false Y)
  have h3 := da L (rep d [true, false] (cons false Y))
  have e : cons false (rep d [true, false] (cons false Y)) = rep d [false, true] (cons false (cons false Y)) := rot_ft d _
  rw [e] at h3
  exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans (Reach.of_steps h3))

/-- **The drain step, at least one separator 0 in front.**  From `C> 1 (10)^(a+2) 0 (10)^(b₁+1) ... 0 (10)^(bₖ+1)
1 (10)^(c+1) R` at the left end the head comes back to the left end with
`C> 1 (10)^(a+4) 1 (10)^(b₁+1) ... 1 (10)^(bₖ+1) 0 (10)^c R`. -/
theorem drain_cons (a c : Nat) (bs : List Nat) (d : Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [d]) (cons true (rep (c + 1) [true, false] R)))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O (bs ++ [d]) (cons false (rep c [true, false] R)))), .C⟩ := by
  have h0 := p0 a (Z (bs ++ [d]) (cons true (rep (c + 1) [true, false] R)))
  have h1 := rpass (bs ++ [d]) (rep (a + 2) [false, true] (cons false (cons true blank)))
    (cons true (rep (c + 1) [true, false] R))
  rw [Lz_append] at h1
  have h2 := turn d (Lz bs (rep (a + 2) [false, true] (cons false (cons true blank)))) (rep c [true, false] R)
  have h3 := lpass bs (rep (a + 2) [false, true] (cons false (cons true blank)))
    (Wz [d] (cons false (cons false (rep c [true, false] R))))
  rw [Wz_zero [d]] at h2
  rw [Wz_zero [d], Wz_zero bs, rot_tf] at h3
  have h4 := pf a (O bs (O [d] (cons false (rep c [true, false] R))))
  have e1 : O bs (O [d] (cons false (rep c [true, false] R))) = O (bs ++ [d]) (cons false (rep c [true, false] R)) := by
    rw [O_append]; rfl
  have e2 : ∀ V : Tape, cons true (cons true (cons false (cons true (rep (a + 2) [false, true] (cons false V)))))
      = cons true (rep (a + 4) [true, false] V) := by
    intro V
    have h := rep_app_comm (a + 2) [true, false] V
    simp only [app_cons, app_nil] at h
    rw [rot_tf, h]
    rfl
  rw [e1, e2] at h4
  rw [e1] at h3
  exact (Reach.of_steps h0).trans (h1.trans (h2.trans (h3.trans (Reach.of_steps h4))))

/-- **The drain step for any list.**  `bs` are the counters behind the leading separators 0 (possibly none). -/
theorem drain (a c : Nat) (bs : List Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z bs (cons true (rep (c + 1) [true, false] R)))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O bs (cons false (rep c [true, false] R)))), .C⟩ := by
  rcases List.eq_nil_or_concat bs with h | ⟨bs', d, h⟩
  · subst h
    exact Reach.of_steps (b0 a (rep c [true, false] R))
  · subst h
    rw [List.concat_eq_append]
    exact drain_cons a c bs' d R

/-! ## Where the list can halt

The drain step needs every counter it crosses, and the one it takes from, to be non-empty.  Two empty counters in a
row behind separators 0, followed by a third separator 0 with a non-empty counter, stop the machine: on the way
out C stands on `0 0 0 0 1`.  So whether the list halts depends on the sizes of the counters, not on its shape. -/

/-- C going right onto `0 0 0 0 1` halts. -/
theorem halts_two_empty (L Y : Tape) :
    TM.Halts trans ⟨L, cons false (cons false (cons false (cons false (cons true Y)))), .C⟩ :=
  ⟨4, _, halt5 L Y, rfl⟩

/-- A run on lists that stops is a halting run. -/
theorem halts_of_fsteps {n : Nat} {c c' : TM.FCfg St} (h : TM.fsteps trans n c = some c')
    (hc : TM.fstep trans c' = none) :
    TM.Halts trans c.toCfg :=
  ⟨n, c'.toCfg, by rw [TM.FCfg.steps_eq, h]; rfl, by rw [TM.FCfg.step_eq, hc]; rfl⟩

/-- A list of the shape the run produces that halts: `C> 1 (10)^3 0 (10)^3 1 (10)^2 1 (10)^2` on blank tape, after
six drain steps (466 machine steps).  The two counters of size 2 run out together. -/
theorem small_list_halts :
    TM.Halts trans (TM.FCfg.toCfg ⟨[], [true, true, false, true, false, true, false, false, true, false, true, false,
      true, false, true, true, false, true, false, true, true, false, true, false], .C⟩) := by
  have h : ∃ c', TM.fsteps trans 466 (⟨[], [true, true, false, true, false, true, false, false, true, false, true, false,
      true, false, true, true, false, true, false, true, true, false, true, false], .C⟩ : TM.FCfg St) = some c'
      ∧ TM.fstep trans c' = none := by decide +kernel
  obtain ⟨c', h1, h2⟩ := h
  exact halts_of_fsteps h1 h2

/-! ## Overflow

When every separator is 0 the head runs off the right end of the list.  It appends a counter `(10)^1` behind a
separator 1, comes back turning every separator into 1, and at the left end starts again from a short wall: the old
wall becomes the first counter, and the trip ends with a drain step that takes one copy from what was the first
counter.  `overflow` proves this for a list of at least one counter, every counter of size at least 2. -/

/-- The left side of the head at the right end, without its nearest cell (the cell under the head on the way back),
for counters of sizes `b + 2`. -/
def LzA : List Nat → Tape → Tape
  | [], T => T
  | b :: bs, T => LzA bs (cons true (rep b [false, true] (cons true (cons true (cons true (cons false T))))))

theorem Lz_succ (bs : List Nat) : ∀ T : Tape, Lz (bs.map (· + 1)) (cons false T) = cons false (LzA bs T) := by
  induction bs with
  | nil => intro T; rfl
  | cons b bs ih =>
    intro T
    exact ih (cons true (rep b [false, true] (cons true (cons true (cons true (cons false T))))))

/-- The way back from the right end: the head crosses every counter, leaving it behind a separator 1. -/
theorem lpassO (bs : List Nat) : ∀ (T R : Tape),
    Reach ⟨LzA bs T, cons false (cons false R), .A⟩ ⟨T, cons false (cons false (O (bs.map (· + 1)) R)), .A⟩ := by
  induction bs with
  | nil => intro T R; exact Reach.refl _
  | cons b bs ih =>
    intro T R
    have h0 := ih (cons true (rep b [false, true] (cons true (cons true (cons true (cons false T)))))) R
    have h1 := zl b (cons true (cons true (cons true (cons true (cons false T))))) (O (bs.map (· + 1)) R)
    rw [← rot_tf] at h1
    have h2 := m3 T (rep b [true, false] (O (bs.map (· + 1)) R))
    exact h0.trans ((Reach.of_steps h1).trans (Reach.of_steps h2))

/-- **Overflow.**  From `C> 1 (10)^(a+2) 0 (10)^(b+2) 0 (10)^(b₂+2) ... 0 (10)^(bₖ+2)` on blank tape the head comes back
to the left end with `C> 1 (10)^2 1 (10)^(a+3) 0 (10)^(b+1) 1 (10)^(b₂+2) ... 1 (10)^(bₖ+2) 1 (10)^1`: the wall is 2,
the old wall is a counter one copy larger behind a separator 1, the first counter has lost one copy, every other
separator is 1, and there is a new last counter of one copy. -/
theorem overflow (a b : Nat) (bs : List Nat) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z ((b :: bs).map (· + 1)) blank)), .C⟩
      ⟨blank, cons true (rep 2 [true, false] (cons true (rep (a + 3) [true, false] (cons false (rep (b + 1) [true, false]
        (O (bs.map (· + 1)) (cons true (cons true (cons false blank))))))))), .C⟩ := by
  have eL : rep (a + 2) [false, true] (cons false (cons true blank))
      = cons false (cons true (rep (a + 2) [false, true] blank)) := by
    have h := rep_app_comm (a + 2) [false, true] blank
    simp only [app_cons, app_nil] at h
    exact h
  have h0 := p0 a (Z ((b :: bs).map (· + 1)) blank)
  have h1 := rpass ((b :: bs).map (· + 1)) (rep (a + 2) [false, true] (cons false (cons true blank))) blank
  rw [eL] at h0
  rw [eL, Lz_succ, cons_false_blank] at h1
  have h2 := te (LzA (b :: bs) (cons true (rep (a + 2) [false, true] blank)))
  rw [cons_false_blank] at h2
  have h3 := lpassO (b :: bs) (cons true (rep (a + 2) [false, true] blank)) (cons true (cons true (cons false blank)))
  have h4 := zl (a + 2) (cons true blank) (O ((b :: bs).map (· + 1)) (cons true (cons true (cons false blank))))
  rw [← rot_tf] at h4
  have h5 := le (rep (a + 2) [true, false] (O ((b :: bs).map (· + 1)) (cons true (cons true (cons false blank)))))
  have h6 := ph2 (a + 2) (rep (b + 1) [true, false] (O (bs.map (· + 1)) (cons true (cons true (cons false blank)))))
  exact (Reach.of_steps h0).trans (h1.trans ((Reach.of_steps h2).trans (h3.trans ((Reach.of_steps h4).trans
    ((Reach.of_steps h5).trans (Reach.of_steps h6))))))

/-! ## Merge

An empty counter behind a separator 0, followed by a separator 1 with a counter behind it: the head closes the gap,
so the counters on both sides of the empty one become one counter behind a separator 1.  The rest of the trip is
that of a drain step. -/

/-- The merge turn and the way back across the counter in front of the empty one. -/
theorem turnM (d c : Nat) (L R : Tape) :
    Reach ⟨rep (d + 1) [false, true] (cons true (cons true (cons true L))),
        cons false (cons false (cons true (cons true (cons false (rep c [true, false] R))))), .C⟩
      ⟨cons true L, cons true (cons false (cons true (rep (d + c + 3) [true, false] R))), .A⟩ := by
  have h1 := tm (cons true (rep d [false, true] (cons true (cons true (cons true L))))) (rep c [true, false] R)
  have h2 := dx d (cons true (cons true (cons true (cons true L)))) (cons true (cons false (cons true (cons false
    (rep c [true, false] R)))))
  rw [← rot_tf] at h2
  have h3 := da L (rep d [true, false] (cons true (cons false (cons true (cons false (rep c [true, false] R))))))
  have e : cons true (cons false (rep d [true, false] (cons true (cons false (cons true (cons false
      (rep c [true, false] R))))))) = rep (d + c + 3) [true, false] R := by
    rw [show d + c + 3 = 1 + (d + (2 + c)) by omega, rep_add, rep_add, rep_add]; rfl
  rw [e] at h3
  exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans (Reach.of_steps h3))

/-- **Merge.**  From `C> 1 (10)^(a+2) 0 (10)^(b₁+1) ... 0 (10)^(bₖ+1) 0 (10)^(d+2) 0 1 (10)^(c+1) R` at the left end
(the counter between `(10)^(d+2)` and `(10)^(c+1)` is empty) the head comes back to the left end with
`C> 1 (10)^(a+4) 1 (10)^(b₁+1) ... 1 (10)^(bₖ+1) 1 (10)^(d+c+3) R`. -/
theorem merge (a c : Nat) (bs : List Nat) (d : Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [d + 1])
        (cons false (cons true (rep (c + 1) [true, false] R))))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O bs (cons true (rep (d + c + 3) [true, false] R)))), .C⟩ := by
  have h0 := p0 a (Z (bs ++ [d + 1]) (cons false (cons true (rep (c + 1) [true, false] R))))
  have h1 := rpass (bs ++ [d + 1]) (rep (a + 2) [false, true] (cons false (cons true blank)))
    (cons false (cons true (rep (c + 1) [true, false] R)))
  rw [Lz_append] at h1
  have h2 := turnM d c (Lz bs (rep (a + 2) [false, true] (cons false (cons true blank)))) R
  have h3 := lpass bs (rep (a + 2) [false, true] (cons false (cons true blank)))
    (cons false (cons true (rep (d + c + 3) [true, false] R)))
  rw [Wz_zero bs, rot_tf] at h3
  have h4 := pf a (O bs (cons true (rep (d + c + 3) [true, false] R)))
  have e2 : ∀ V : Tape, cons true (cons true (cons false (cons true (rep (a + 2) [false, true] (cons false V)))))
      = cons true (rep (a + 4) [true, false] V) := by
    intro V
    have h := rep_app_comm (a + 2) [true, false] V
    simp only [app_cons, app_nil] at h
    rw [rot_tf, h]
    rfl
  rw [e2] at h4
  exact (Reach.of_steps h0).trans (h1.trans (h2.trans (h3.trans (Reach.of_steps h4))))

/-! ## Merge-overflow

An empty counter behind a separator 0 with only separators 0 after it.  The head marks the gap, runs off the right
end as in an overflow, and on the way back closes the gap: the counters on both sides of the empty one become one
counter, every separator becomes 1, a counter of one copy is added at the far end and the wall gains two. -/

/-- **Merge-overflow.**  From `C> 1 (10)^(a+2) 0 (10)^(b₁+1) ... 0 (10)^(bₖ+1) 0 (10)^(d+2) 0 0 (10)^(c+2)
0 (10)^(c₂+2) ... 0 (10)^(cⱼ+2)` on blank tape (the counter between `(10)^(d+2)` and `(10)^(c+2)` is empty) the head
comes back to the left end with
`C> 1 (10)^(a+4) 1 (10)^(b₁+1) ... 1 (10)^(bₖ+1) 1 (10)^(d+c+4) 1 (10)^(c₂+2) ... 1 (10)^(cⱼ+2) 1 (10)^1`. -/
theorem merge_overflow (a c d : Nat) (bs cs : List Nat) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [d + 1])
        (cons false (Z ((c :: cs).map (· + 1)) blank)))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O bs (cons true (rep (d + c + 4) [true, false]
        (O (cs.map (· + 1)) (cons true (cons true (cons false blank)))))))), .C⟩ := by
  let L0 : Tape := rep (a + 2) [false, true] (cons false (cons true blank))
  let Q : Tape := cons true (cons true (cons true (Lz bs L0)))
  let W : Tape := Z (cs.map (· + 1)) blank
  let R0 : Tape := O (cs.map (· + 1)) (cons true (cons true (cons false blank)))
  let X : Tape := cons true (cons true (rep (d + 1) [false, true] Q))
  let T1 : Tape := cons true (rep (c + 1) [false, true] X)
  have h0 := p0 a (Z (bs ++ [d + 1]) (cons false (Z ((c :: cs).map (· + 1)) blank)))
  have h1 := rpass (bs ++ [d + 1]) L0 (cons false (Z ((c :: cs).map (· + 1)) blank))
  rw [Lz_append] at h1
  have h2 := g0 (rep (d + 1) [false, true] Q) (rep (c + 1) [true, false] W)
  have h3 := rx (c + 2) X (cons false W)
  rw [← rot_ft] at h3
  have h4 := rpass (cs.map (· + 1)) (rep (c + 2) [false, true] X) blank
  have e4 : rep (c + 2) [false, true] X = cons false T1 := rfl
  rw [e4, Lz_succ, cons_false_blank] at h4
  have h5 := te (LzA cs T1)
  rw [cons_false_blank] at h5
  have h6 := lpassO cs T1 (cons true (cons true (cons false blank)))
  have h7 := zl (c + 1) (cons true X) R0
  rw [← rot_tf] at h7
  have h8 := gA (cons true (rep d [false, true] Q)) (rep (c + 1) [true, false] R0)
  have h9 := dx d (cons true Q) (cons true (cons false (cons true (cons false (rep (c + 1) [true, false] R0)))))
  rw [← rot_tf] at h9
  have h10 := da (Lz bs L0) (rep d [true, false] (cons true (cons false (cons true (cons false
    (rep (c + 1) [true, false] R0))))))
  have e : cons true (cons false (rep d [true, false] (cons true (cons false (cons true (cons false
      (rep (c + 1) [true, false] R0))))))) = rep (d + c + 4) [true, false] R0 := by
    conv => rhs; rw [show d + c + 4 = 1 + (d + (2 + (c + 1))) by omega, rep_add, rep_add, rep_add]
    rfl
  rw [e] at h10
  have h11 := lpass bs L0 (cons false (cons true (rep (d + c + 4) [true, false] R0)))
  rw [Wz_zero bs, rot_tf] at h11
  have h12 := pf a (O bs (cons true (rep (d + c + 4) [true, false] R0)))
  have e2 : ∀ V : Tape, cons true (cons true (cons false (cons true (rep (a + 2) [false, true] (cons false V)))))
      = cons true (rep (a + 4) [true, false] V) := by
    intro V
    have h := rep_app_comm (a + 2) [true, false] V
    simp only [app_cons, app_nil] at h
    rw [rot_tf, h]
    rfl
  rw [e2] at h12
  exact (Reach.of_steps h0).trans (h1.trans ((Reach.of_steps h2).trans ((Reach.of_steps h3).trans (h4.trans
    ((Reach.of_steps h5).trans (h6.trans ((Reach.of_steps h7).trans ((Reach.of_steps h8).trans
    ((Reach.of_steps h9).trans ((Reach.of_steps h10).trans (h11.trans (Reach.of_steps h12))))))))))))

/-! ## Rebuild

An empty counter behind a separator 0, then another separator 0, and a separator 1 further on.  The head marks the
gap with `11`, does the drain step in the part after the gap, and on the way back bounces once at the gap: the empty
counter is refilled with two copies taken from its left neighbour.  From there the trip is the second half of an
overflow: the head comes back to the left end turning every separator into 1 and starts again from the short wall
`0100` (`rebuild_far`, `rebuild_near`); the drain step from the short wall is `short_wall`. -/

/-- The way out of a rebuild, up to the first counter after the gap. -/
theorem rebuild_out (a c d : Nat) (bs : List Nat) (W : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs.map (· + 1) ++ [d + 2])
        (cons false (cons false (rep (c + 1) [true, false] W))))), .C⟩
      ⟨rep (c + 1) [false, true] (cons true (cons true (rep (d + 2) [false, true] (cons true (cons true (cons true
        (cons false (LzA bs (cons true (rep (a + 2) [false, true] blank)))))))))), cons false W, .C⟩ := by
  have eL : rep (a + 2) [false, true] (cons false (cons true blank))
      = cons false (cons true (rep (a + 2) [false, true] blank)) := by
    have h := rep_app_comm (a + 2) [false, true] blank
    simp only [app_cons, app_nil] at h
    exact h
  have h0 := p0 a (Z (bs.map (· + 1) ++ [d + 2]) (cons false (cons false (rep (c + 1) [true, false] W))))
  have h1 := rpass (bs.map (· + 1) ++ [d + 2]) (rep (a + 2) [false, true] (cons false (cons true blank)))
    (cons false (cons false (rep (c + 1) [true, false] W)))
  rw [Lz_append, eL, Lz_succ] at h1
  rw [eL] at h0
  have h2 := g0 (rep (d + 2) [false, true] (cons true (cons true (cons true
    (cons false (LzA bs (cons true (rep (a + 2) [false, true] blank)))))))) (rep c [true, false] W)
  have h3 := rx (c + 1) (cons true (cons true (rep (d + 2) [false, true] (cons true (cons true (cons true
    (cons false (LzA bs (cons true (rep (a + 2) [false, true] blank)))))))))) (cons false W)
  rw [← rot_ft] at h3
  exact (Reach.of_steps h0).trans (h1.trans ((Reach.of_steps h2).trans (Reach.of_steps h3)))

/-- The way back of a rebuild from the gap to the left end: every separator becomes 1 and the head starts again
from the short wall `0100`. -/
theorem rebuild_back (a d : Nat) (bs : List Nat) (V : Tape) :
    Reach ⟨cons true (rep d [false, true] (cons true (cons true (cons true
        (cons false (LzA bs (cons true (rep (a + 2) [false, true] blank)))))))),
        cons false (cons false (cons true (cons true (cons false (cons true (cons false V)))))), .A⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 3) [true, false] (O (bs.map (· + 1))
        (cons true (rep (d + 2) [true, false] (cons true (rep 2 [true, false] V))))))))), .C⟩ := by
  have k1 := zl d (cons true (cons true (cons true (cons true
    (cons false (LzA bs (cons true (rep (a + 2) [false, true] blank))))))))
    (cons true (cons true (cons false (cons true (cons false V)))))
  rw [← rot_tf] at k1
  have k2 := m3 (LzA bs (cons true (rep (a + 2) [false, true] blank)))
    (rep d [true, false] (cons true (cons true (cons false (cons true (cons false V))))))
  have k3 := lpassO bs (cons true (rep (a + 2) [false, true] blank))
    (cons true (rep (d + 2) [true, false] (cons true (rep 2 [true, false] V))))
  have k4 := zl (a + 2) (cons true blank) (O (bs.map (· + 1))
    (cons true (rep (d + 2) [true, false] (cons true (rep 2 [true, false] V)))))
  rw [← rot_tf] at k4
  have k5 := le (rep (a + 2) [true, false] (O (bs.map (· + 1))
    (cons true (rep (d + 2) [true, false] (cons true (rep 2 [true, false] V))))))
  exact (Reach.of_steps k1).trans ((Reach.of_steps k2).trans (k3.trans ((Reach.of_steps k4).trans
    (Reach.of_steps k5))))

/-- **Rebuild, the turn two or more counters after the gap.**  From
`C> 1 (10)^(a+2) 0 (10)^(b₁+2) ... 0 (10)^(bₖ+2) 0 (10)^(d+3) 0 0 (10)^(c+1) 0 (10)^(c₁+1) ... 0 (10)^(cⱼ+1) 0 (10)^(e+1)
1 (10)^(x+1) R` (the counter between `(10)^(d+3)` and `(10)^(c+1)` is empty) the head reaches the left end with the
short wall: `C> 0100 (10)^(a+3) 1 (10)^(b₁+2) ... 1 (10)^(bₖ+2) 1 (10)^(d+2) 1 (10)^2 0 (10)^(c+1) 1 (10)^(c₁+1) ...
1 (10)^(cⱼ+1) 1 (10)^(e+1) 0 (10)^x R`. -/
theorem rebuild_far (a c d e x : Nat) (bs cs : List Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs.map (· + 1) ++ [d + 2])
        (cons false (cons false (rep (c + 1) [true, false] (Z (cs ++ [e])
          (cons true (rep (x + 1) [true, false] R)))))))), .C⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 3) [true, false] (O (bs.map (· + 1))
        (cons true (rep (d + 2) [true, false] (cons true (rep 2 [true, false] (cons false (rep (c + 1) [true, false]
          (O cs (O [e] (cons false (rep x [true, false] R))))))))))))))), .C⟩ := by
  let Q : Tape := cons true (cons true (cons true (cons false (LzA bs (cons true (rep (a + 2) [false, true] blank))))))
  let X : Tape := cons true (cons true (rep (d + 2) [false, true] Q))
  let G : Tape := rep (c + 1) [false, true] X
  let Oc : Tape := O cs (O [e] (cons false (rep x [true, false] R)))
  have out := rebuild_out a c d bs (Z (cs ++ [e]) (cons true (rep (x + 1) [true, false] R)))
  have r1 := rpass (cs ++ [e]) G (cons true (rep (x + 1) [true, false] R))
  rw [Lz_append] at r1
  have r2 := turn e (Lz cs G) (rep x [true, false] R)
  have r3 := lpass cs G (Wz [e] (cons false (cons false (rep x [true, false] R))))
  rw [Wz_zero [e]] at r2
  rw [Wz_zero [e], Wz_zero cs] at r3
  have r4 := ax (c + 1) (cons true X) (cons false Oc)
  rw [← rot_tf] at r4
  have r5 := gB (rep d [false, true] Q) (rep (c + 1) [false, true] (cons false Oc))
  have back := rebuild_back a d bs (rep (c + 1) [false, true] (cons false Oc))
  have eY : rep (c + 1) [false, true] (cons false Oc) = cons false (rep (c + 1) [true, false] Oc) :=
    (rot_ft (c + 1) Oc).symm
  rw [eY] at back r5
  rw [eY] at r4
  exact out.trans (r1.trans (r2.trans (r3.trans ((Reach.of_steps r4).trans ((Reach.of_steps r5).trans back)))))

/-- **Rebuild, the turn at the first counter after the gap.**  From
`C> 1 (10)^(a+2) 0 (10)^(b₁+2) ... 0 (10)^(bₖ+2) 0 (10)^(d+3) 0 0 (10)^(c+1) 1 (10)^(x+1) R` the head reaches the left end
with the short wall: `C> 0100 (10)^(a+3) 1 (10)^(b₁+2) ... 1 (10)^(bₖ+2) 1 (10)^(d+2) 1 (10)^2 0 (10)^(c+1) 0 (10)^x R`. -/
theorem rebuild_near (a c d x : Nat) (bs : List Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs.map (· + 1) ++ [d + 2])
        (cons false (cons false (rep (c + 1) [true, false] (cons true (rep (x + 1) [true, false] R))))))), .C⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 3) [true, false] (O (bs.map (· + 1))
        (cons true (rep (d + 2) [true, false] (cons true (rep 2 [true, false] (cons false (rep (c + 1) [true, false]
          (cons false (rep x [true, false] R))))))))))))), .C⟩ := by
  let Q : Tape := cons true (cons true (cons true (cons false (LzA bs (cons true (rep (a + 2) [false, true] blank))))))
  let X : Tape := cons true (cons true (rep (d + 2) [false, true] Q))
  let G : Tape := rep (c + 1) [false, true] X
  have out := rebuild_out a c d bs (cons true (rep (x + 1) [true, false] R))
  have n1 := tn G (rep x [true, false] R)
  have n2 := dx (c + 1) (cons true X) (cons false (rep x [true, false] R))
  rw [← rot_tf] at n2
  have n3 := gD (rep d [false, true] Q) (rep (c + 1) [true, false] (cons false (rep x [true, false] R)))
  have back := rebuild_back a d bs (cons false (rep (c + 1) [true, false] (cons false (rep x [true, false] R))))
  exact out.trans ((Reach.of_steps n1).trans ((Reach.of_steps n2).trans ((Reach.of_steps n3).trans back)))

/-- **The drain step from the short wall**, which ends a rebuild (and an overflow): from
`C> 0100 (10)^(a+3) 1 (10)^(b+2) Y` the head comes back to the left end with `C> 1 (10)^2 1 (10)^(a+3) 0 (10)^(b+1) Y`.
The wall is 2, the old wall is a counter behind a separator 1, and the first counter has lost one copy. -/
theorem short_wall (a b : Nat) (Y : Tape) :
    Reach ⟨blank, cons false (cons true (cons false (cons false (rep (a + 3) [true, false]
        (cons true (rep (b + 2) [true, false] Y)))))), .C⟩
      ⟨blank, cons true (rep 2 [true, false] (cons true (rep (a + 3) [true, false]
        (cons false (rep (b + 1) [true, false] Y))))), .C⟩ :=
  Reach.of_steps (ph2 (a + 2) (rep (b + 1) [true, false] Y))

/-! ## The four rules for counters of any size

The statements above ask for counters of at least two copies where the head comes back from the right end.  This
section removes most of those conditions.  The way back from the right end is done for counters of any size
(`lpassL`), the turn at the right end for a last counter of one copy as well (`right_end`), and the drain step in
the part after a gap is separated from the rest of a rebuild (`RestStep`). -/

/-- Coming back in A, the head leaves `111` (a counter crossed on the way out) as a separator 1; `x` is the cell
it stops on. -/
theorem m3x (x : Bool) (L R : Tape) :
    steps 7 ⟨cons true (cons true (cons true (cons true (cons x L)))), cons false (cons false R), .A⟩
      = some ⟨L, cons x (cons false (cons true (cons true (cons false (cons true (cons false R)))))), .A⟩ := by
  cases x <;> rfl

/-- The same for a counter of one copy. -/
theorem lax (x : Bool) (L R : Tape) :
    steps 3 ⟨cons true (cons true (cons x L)), cons true R, .A⟩
      = some ⟨L, cons x (cons false (cons true (cons true R))), .A⟩ := by
  cases x <;> rfl

/-- The head, coming back in A, on the last cell of a crossed counter of `b + 1` copies (`111 (10)^b` on the tape);
`T` is the tape left of that counter and `R` the tape two cells right of the head. -/
def atA : Nat → Tape → Tape → Config
  | 0, T, R => ⟨cons true (cons true T), cons true (cons false R), .A⟩
  | b + 1, T, R => ⟨cons true (rep b [false, true] (cons true (cons true (cons true T)))),
      cons false (cons false R), .A⟩

/-- Crossing one counter on the way back: it ends up behind a separator 1. -/
theorem crossOne (b : Nat) (x : Bool) (L R : Tape) :
    Reach (atA b (cons x L) R) ⟨L, cons x (cons false (O [b] R)), .A⟩ := by
  cases b with
  | zero => exact Reach.of_steps (lax x L (cons false R))
  | succ b =>
    have h1 := zl b (cons true (cons true (cons true (cons true (cons x L))))) R
    rw [← rot_tf] at h1
    have h2 := m3x x L (rep b [true, false] R)
    exact (Reach.of_steps h1).trans (Reach.of_steps h2)

/-- `Lz` and `O` for a list given nearest counter first. -/
def LzR : List Nat → Tape → Tape
  | [], L => L
  | b :: rs, L => rep b [false, true] (cons true (cons true (cons true (LzR rs L))))

def OR : List Nat → Tape → Tape
  | [], R => R
  | b :: rs, R => OR rs (O [b] R)

theorem LzR_rev (rs : List Nat) (L : Tape) : LzR rs L = Lz rs.reverse L := by
  induction rs with
  | nil => rfl
  | cons b rs ih => simp only [LzR, List.reverse_cons, Lz_append, ih]

theorem OR_rev (rs : List Nat) : ∀ R : Tape, OR rs R = O rs.reverse R := by
  induction rs with
  | nil => intro R; rfl
  | cons b rs ih => intro R; simp only [OR, List.reverse_cons, O_append, ih]; rfl

theorem lpassR (rs : List Nat) : ∀ (b : Nat) (T R : Tape),
    Reach (atA b (LzR rs (cons false T)) R) ⟨T, cons false (cons false (OR rs (O [b] R))), .A⟩ := by
  induction rs with
  | nil => intro b T R; exact crossOne b false T R
  | cons b' rs ih =>
    intro b T R
    cases b' with
    | zero => exact (crossOne b true (cons true (cons true (LzR rs (cons false T)))) R).trans (ih 0 T (O [b] R))
    | succ b' =>
      exact (crossOne b false (cons true (rep b' [false, true] (cons true (cons true (cons true
        (LzR rs (cons false T))))))) R).trans (ih (b' + 1) T (O [b] R))

/-- **The way back from the right end, counters of any size.**  Every counter ends up behind a separator 1. -/
theorem lpassL (bs : List Nat) (b : Nat) (T R : Tape) :
    Reach (atA b (Lz bs (cons false T)) R) ⟨T, cons false (cons false (O (bs ++ [b]) R)), .A⟩ := by
  have h := lpassR bs.reverse b T R
  rw [LzR_rev, OR_rev, List.reverse_reverse] at h
  have e : O bs (O [b] R) = O (bs ++ [b]) R := by rw [O_append]; rfl
  rw [e] at h
  exact h

/-- The same, started on the cell next to the list whatever the list is. -/
theorem lpassTop (bs : List Nat) (T R : Tape) :
    ∃ x L, Lz bs (cons false T) = cons x L ∧
      Reach ⟨L, cons x (cons false R), .A⟩ ⟨T, cons false (cons false (O bs R)), .A⟩ := by
  rcases List.eq_nil_or_concat bs with h | ⟨bs', b, h⟩
  · subst h; exact ⟨false, T, rfl, Reach.refl _⟩
  · subst h
    rw [List.concat_eq_append, Lz_append]
    cases b with
    | zero => exact ⟨true, cons true (cons true (Lz bs' (cons false T))), rfl, lpassL bs' 0 T R⟩
    | succ b =>
      exact ⟨false, cons true (rep b [false, true] (cons true (cons true (cons true (Lz bs' (cons false T)))))), rfl,
        lpassL bs' (b + 1) T R⟩

/-- **The right end, any list.**  With only separators 0 ahead the head runs off the right end, appends a counter
of one copy and comes back to where it started, every separator now 1. -/
theorem right_end (cs : List Nat) (T : Tape) :
    Reach ⟨cons false T, cons false (Z cs blank), .C⟩
      ⟨T, cons false (cons false (O cs (cons true (cons true (cons false blank))))), .A⟩ := by
  rcases List.eq_nil_or_concat cs with h | ⟨cs', b, h⟩
  · subst h
    have h1 := te T
    rw [cons_false_blank] at h1
    have e : (⟨cons false T, cons false (Z [] blank), .C⟩ : Config) = ⟨cons false T, blank, .C⟩ := by
      simp only [Z, cons_false_blank]
    rw [e]
    exact Reach.of_steps h1
  · subst h
    rw [List.concat_eq_append]
    have h1 := rpass (cs' ++ [b]) (cons false T) blank
    rw [cons_false_blank, Lz_append] at h1
    refine h1.trans ?_
    cases b with
    | zero =>
      have h2 := te1 (cons true (cons true (Lz cs' (cons false T))))
      rw [cons_false_blank] at h2
      exact (Reach.of_steps h2).trans (lpassL cs' 0 T _)
    | succ b =>
      have h2 := te (cons true (rep b [false, true] (cons true (cons true (cons true (Lz cs' (cons false T)))))))
      rw [cons_false_blank] at h2
      exact (Reach.of_steps h2).trans (lpassL cs' (b + 1) T _)

theorem wall_eq (a : Nat) : rep (a + 2) [false, true] (cons false (cons true blank))
    = cons false (cons true (rep (a + 2) [false, true] blank)) := by
  have h := rep_app_comm (a + 2) [false, true] blank
  simp only [app_cons, app_nil] at h
  exact h

/-- From the left end of the list back to the short wall. -/
theorem to_short_wall (a : Nat) (Y : Tape) :
    Reach ⟨cons true (rep (a + 2) [false, true] blank), cons false (cons false Y), .A⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 3) [true, false] Y)))), .C⟩ := by
  have k4 := zl (a + 2) (cons true blank) Y
  rw [← rot_tf] at k4
  exact (Reach.of_steps k4).trans (Reach.of_steps (le (rep (a + 2) [true, false] Y)))

/-- **Overflow, any list** (also the empty one, and counters of one copy): from `C> 1 (10)^(a+2) 0 (10)^(c₁+1) ...
0 (10)^(cₖ+1)` on blank tape the head reaches the left end with the short wall,
`C> 0100 (10)^(a+3) 1 (10)^(c₁+1) ... 1 (10)^(cₖ+1) 1 (10)^1`.  `short_wall` is the rest of the trip. -/
theorem overflow_any (a : Nat) (cs : List Nat) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z cs blank)), .C⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 3) [true, false]
        (O cs (cons true (cons true (cons false blank)))))))), .C⟩ := by
  have h0 := p0 a (Z cs blank)
  rw [wall_eq] at h0
  exact (Reach.of_steps h0).trans ((right_end cs _).trans (to_short_wall a _))

/-- **The drain step from the short wall**, which ends an overflow and a rebuild: from
`C> 0100 (10)^(n+1) 1 10 Y` the head comes back to the left end with `C> 1 (10)^2 1 (10)^(n+1) 0 Y`.  The wall is 2,
the old wall is a counter behind a separator 1, and the first counter has lost one copy. -/
theorem short_wall_any (n : Nat) (Y : Tape) :
    Reach ⟨blank, cons false (cons true (cons false (cons false (rep (n + 1) [true, false]
        (cons true (cons true (cons false Y))))))), .C⟩
      ⟨blank, cons true (rep 2 [true, false] (cons true (rep (n + 1) [true, false] (cons false Y)))), .C⟩ :=
  Reach.of_steps (ph2 n Y)

/-- The part of the list after a gap makes its drain step: started at the first counter after the gap (of `c + 1`
copies, already crossed, `X` left of it) with `W` ahead, the head comes back to the gap with `Oc` behind that
counter. -/
def RestStep (W Oc : Tape) : Prop := ∀ (c : Nat) (X : Tape),
  Reach ⟨rep (c + 1) [false, true] X, cons false W, .C⟩
    ⟨cons true X, cons true (cons false (rep (c + 1) [true, false] Oc)), .A⟩

/-- The turn at the first counter after the gap: `1 (10)^(x+1) R` becomes `0 (10)^x R`. -/
theorem rest_near (x : Nat) (R : Tape) :
    RestStep (cons true (rep (x + 1) [true, false] R)) (cons false (rep x [true, false] R)) := by
  intro c X
  have n1 := tn (rep (c + 1) [false, true] X) (rep x [true, false] R)
  have n2 := dx (c + 1) (cons true X) (cons false (rep x [true, false] R))
  rw [← rot_tf] at n2
  have n3 := da2 (cons true X) (rep (c + 1) [true, false] (cons false (rep x [true, false] R)))
  exact (Reach.of_steps n1).trans ((Reach.of_steps n2).trans (Reach.of_steps n3))

/-- The turn further on: `0 (10)^(c₁+1) ... 0 (10)^(cⱼ+1) 0 (10)^(e+1) 1 (10)^(x+1) R` becomes
`1 (10)^(c₁+1) ... 1 (10)^(cⱼ+1) 1 (10)^(e+1) 0 (10)^x R`. -/
theorem rest_far (e x : Nat) (cs : List Nat) (R : Tape) :
    RestStep (Z (cs ++ [e]) (cons true (rep (x + 1) [true, false] R)))
      (O cs (O [e] (cons false (rep x [true, false] R)))) := by
  intro c X
  have r1 := rpass (cs ++ [e]) (rep (c + 1) [false, true] X) (cons true (rep (x + 1) [true, false] R))
  rw [Lz_append] at r1
  have r2 := turn e (Lz cs (rep (c + 1) [false, true] X)) (rep x [true, false] R)
  have r3 := lpass cs (rep (c + 1) [false, true] X) (Wz [e] (cons false (cons false (rep x [true, false] R))))
  rw [Wz_zero [e]] at r2
  rw [Wz_zero [e], Wz_zero cs] at r3
  have r4 := ax (c + 1) (cons true X) (cons false (O cs (O [e] (cons false (rep x [true, false] R)))))
  rw [← rot_tf] at r4
  have eY : rep (c + 1) [false, true] (cons false (O cs (O [e] (cons false (rep x [true, false] R)))))
      = cons false (rep (c + 1) [true, false] (O cs (O [e] (cons false (rep x [true, false] R))))) :=
    (rot_ft (c + 1) _).symm
  rw [eY] at r4
  exact r1.trans (r2.trans (r3.trans (Reach.of_steps r4)))

/-- The way out of a rebuild for any list `F` in front of the empty counter (also none). -/
theorem rebuild_outG (a c : Nat) (F : List Nat) (W : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z F (cons false (cons false (rep (c + 1) [true, false] W))))), .C⟩
      ⟨rep (c + 1) [false, true] (cons true (cons true (Lz F (cons false (cons true
        (rep (a + 2) [false, true] blank)))))), cons false W, .C⟩ := by
  have h0 := p0 a (Z F (cons false (cons false (rep (c + 1) [true, false] W))))
  have h1 := rpass F (rep (a + 2) [false, true] (cons false (cons true blank)))
    (cons false (cons false (rep (c + 1) [true, false] W)))
  rw [wall_eq] at h0 h1
  have h2 := g0 (Lz F (cons false (cons true (rep (a + 2) [false, true] blank)))) (rep c [true, false] W)
  have h3 := rx (c + 1) (cons true (cons true (Lz F (cons false (cons true (rep (a + 2) [false, true] blank))))))
    (cons false W)
  rw [← rot_ft] at h3
  exact (Reach.of_steps h0).trans (h1.trans ((Reach.of_steps h2).trans (Reach.of_steps h3)))

/-- **Rebuild, the empty counter directly behind the wall.**  From `C> 1 (10)^(a+2) 0 0 (10)^(c+1) W` the head
reaches the left end with the short wall, `C> 0100 (10)^(a+2) 1 (10)^2 0 (10)^(c+1) Oc`; the wall has lost two
copies to the empty counter. -/
theorem rebuild_wall (a c : Nat) {W Oc : Tape} (h : RestStep W Oc) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (cons false (cons false (rep (c + 1) [true, false] W)))), .C⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 2) [true, false]
        (cons true (rep 2 [true, false] (cons false (rep (c + 1) [true, false] Oc)))))))), .C⟩ := by
  have out := rebuild_outG a c [] W
  have r := h c (cons true (cons true (cons false (cons true (rep (a + 2) [false, true] blank)))))
  have b1 := gB (rep (a + 1) [false, true] blank) (cons false (rep (c + 1) [true, false] Oc))
  have k4 := zl (a + 1) (cons true blank)
    (cons true (cons true (cons false (cons true (cons false (cons false (rep (c + 1) [true, false] Oc)))))))
  rw [← rot_tf] at k4
  have k5 := le (rep (a + 1) [true, false]
    (cons true (cons true (cons false (cons true (cons false (cons false (rep (c + 1) [true, false] Oc))))))))
  exact out.trans (r.trans ((Reach.of_steps b1).trans ((Reach.of_steps k4).trans (Reach.of_steps k5))))

/-- **Rebuild, left neighbour of at least three copies, any counters in front of it.**  From
`C> 1 (10)^(a+2) 0 (10)^(b₁+1) ... 0 (10)^(bₖ+1) 0 (10)^(d+3) 0 0 (10)^(c+1) W` the head reaches the left end with
the short wall, `C> 0100 (10)^(a+3) 1 (10)^(b₁+1) ... 1 (10)^(bₖ+1) 1 (10)^(d+2) 1 (10)^2 0 (10)^(c+1) Oc`. -/
theorem rebuild_big (a c d : Nat) (bs : List Nat) {W Oc : Tape} (h : RestStep W Oc) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [d + 2])
        (cons false (cons false (rep (c + 1) [true, false] W))))), .C⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 3) [true, false] (O (bs ++ [d + 1])
        (cons true (rep 2 [true, false] (cons false (rep (c + 1) [true, false] Oc))))))))), .C⟩ := by
  have out := rebuild_outG a c (bs ++ [d + 2]) W
  rw [Lz_append] at out
  have r := h c (cons true (cons true (rep (d + 2) [false, true] (cons true (cons true (cons true
    (Lz bs (cons false (cons true (rep (a + 2) [false, true] blank))))))))))
  have b1 := gB (rep d [false, true] (cons true (cons true (cons true
    (Lz bs (cons false (cons true (rep (a + 2) [false, true] blank)))))))) (cons false (rep (c + 1) [true, false] Oc))
  have b2 := lpassL bs (d + 1) (cons true (rep (a + 2) [false, true] blank))
    (cons true (cons true (cons false (cons true (cons false (cons false (rep (c + 1) [true, false] Oc)))))))
  exact out.trans (r.trans ((Reach.of_steps b1).trans (b2.trans (to_short_wall a _))))

/-- The bounce at the gap when the left neighbour has two copies. -/
theorem gB2 (x : Bool) (L Y : Tape) :
    steps 21 ⟨cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons x L)))))))),
        cons true Y, .A⟩
      = some ⟨L, cons x (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true
        (cons false Y))))))))), .A⟩ := by
  cases x <;> rfl

/-- **Rebuild, left neighbour of two copies.**  From `C> 1 (10)^(a+2) 0 (10)^(b₁+1) ... 0 (10)^(bₖ+1) 0 (10)^2
0 0 (10)^(c+1) W` the head reaches the left end with the short wall,
`C> 0100 (10)^(a+3) 1 (10)^(b₁+1) ... 1 (10)^(bₖ+1) 1 (10)^1 1 (10)^2 0 (10)^(c+1) Oc`. -/
theorem rebuild_two (a c : Nat) (bs : List Nat) {W Oc : Tape} (h : RestStep W Oc) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [1])
        (cons false (cons false (rep (c + 1) [true, false] W))))), .C⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 3) [true, false] (O bs
        (cons true (cons true (cons false (cons true (rep 2 [true, false]
          (cons false (rep (c + 1) [true, false] Oc)))))))))))), .C⟩ := by
  have out := rebuild_outG a c (bs ++ [1]) W
  rw [Lz_append] at out
  have r := h c (cons true (cons true (rep 1 [false, true] (cons true (cons true (cons true
    (Lz bs (cons false (cons true (rep (a + 2) [false, true] blank))))))))))
  obtain ⟨x, L, hL, hback⟩ := lpassTop bs (cons true (rep (a + 2) [false, true] blank))
    (cons true (cons true (cons false (cons true (cons true (cons false (cons true
      (cons false (cons false (rep (c + 1) [true, false] Oc))))))))))
  rw [hL] at out r
  have b1 := gB2 x L (cons false (rep (c + 1) [true, false] Oc))
  exact out.trans (r.trans ((Reach.of_steps b1).trans (hback.trans (to_short_wall a _))))

/-- The way out of a merge-overflow and back to the gap, for any counters after the gap. -/
theorem mo_out (a c : Nat) (F cs : List Nat) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z F (cons false (Z (c :: cs) blank)))), .C⟩
      ⟨cons true (cons true (cons true (Lz F (cons false (cons true (rep (a + 2) [false, true] blank)))))),
        cons false (cons false (rep c [true, false] (O cs (cons true (cons true (cons false blank)))))), .A⟩ := by
  have out := rebuild_outG a c F (Z cs blank)
  have h1 := right_end cs (cons true (rep c [false, true] (cons true (cons true
    (Lz F (cons false (cons true (rep (a + 2) [false, true] blank))))))))
  have h2 := zl c (cons true (cons true (cons true (Lz F (cons false (cons true (rep (a + 2) [false, true] blank)))))))
    (O cs (cons true (cons true (cons false blank))))
  rw [← rot_tf] at h2
  exact out.trans (h1.trans (Reach.of_steps h2))

theorem wall_back (a : Nat) (V : Tape) :
    cons true (cons true (cons false (cons true (rep (a + 2) [false, true] (cons false V)))))
      = cons true (rep (a + 4) [true, false] V) := by
  have h := rep_app_comm (a + 2) [true, false] V
  simp only [app_cons, app_nil] at h
  rw [rot_tf, h]
  rfl

/-- **Merge-overflow, counters of any size after the gap.**  From `C> 1 (10)^(a+2) 0 (10)^(b₁+1) ... 0 (10)^(bₖ+1)
0 (10)^(d+2) 0 0 (10)^(c+1) 0 (10)^(c₁+1) ... 0 (10)^(cⱼ+1)` on blank tape the head comes back to the left end with
`C> 1 (10)^(a+4) 1 (10)^(b₁+1) ... 1 (10)^(bₖ+1) 1 (10)^(d+c+3) 1 (10)^(c₁+1) ... 1 (10)^(cⱼ+1) 1 (10)^1`. -/
theorem merge_overflow_any (a c d : Nat) (bs cs : List Nat) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [d + 1]) (cons false (Z (c :: cs) blank)))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O bs (cons true (rep (d + c + 3) [true, false]
        (O cs (cons true (cons true (cons false blank)))))))), .C⟩ := by
  let L0 : Tape := rep (a + 2) [false, true] (cons false (cons true blank))
  let Q : Tape := cons true (cons true (cons true (Lz bs L0)))
  let R0 : Tape := O cs (cons true (cons true (cons false blank)))
  have out := mo_out a c (bs ++ [d + 1]) cs
  rw [Lz_append, ← wall_eq] at out
  have h8 := gA (cons true (rep d [false, true] Q)) (rep c [true, false] R0)
  have h9 := dx d (cons true Q) (cons true (cons false (cons true (cons false (rep c [true, false] R0)))))
  rw [← rot_tf] at h9
  have h10 := da (Lz bs L0) (rep d [true, false] (cons true (cons false (cons true (cons false
    (rep c [true, false] R0))))))
  have e : cons true (cons false (rep d [true, false] (cons true (cons false (cons true (cons false
      (rep c [true, false] R0))))))) = rep (d + c + 3) [true, false] R0 := by
    conv => rhs; rw [show d + c + 3 = 1 + (d + (2 + c)) by omega, rep_add, rep_add, rep_add]
    rfl
  rw [e] at h10
  have h11 := lpass bs L0 (cons false (cons true (rep (d + c + 3) [true, false] R0)))
  rw [Wz_zero bs, rot_tf] at h11
  have h12 := pf a (O bs (cons true (rep (d + c + 3) [true, false] R0)))
  rw [wall_back] at h12
  exact out.trans ((Reach.of_steps h8).trans ((Reach.of_steps h9).trans ((Reach.of_steps h10).trans
    (h11.trans (Reach.of_steps h12)))))

/-! ## The wall or a counter of one copy next to the empty counter

The cases the theorems above leave out: the empty counter directly behind the wall (merge, merge-overflow), and a
left neighbour of one copy (merge, merge-overflow, rebuild).  For the two merges the rule of the table is the same.
A rebuild next to a counter of one copy is different: the counter before that one (or the wall) gives the copy, and
an empty counter behind a separator 0 is left in front of the part after the gap, so the next trip is a merge. -/

theorem rep_ft_succ (d : Nat) (V : Tape) :
    rep (d + 1) [false, true] V = cons false (rep d [true, false] (cons true V)) := by
  rw [← rep_app_comm]
  exact (rot_ft d (cons true V)).symm

theorem eqW (n c : Nat) (R : Tape) :
    cons true (cons true (cons false (rep n [true, false] (cons true (cons false (cons true (cons false
      (rep c [true, false] R)))))))) = cons true (rep (n + c + 3) [true, false] R) := by
  conv => rhs; rw [show n + c + 3 = 1 + (n + (2 + c)) by omega, rep_add, rep_add, rep_add]
  rfl

theorem eq1 (n c : Nat) (R : Tape) :
    cons true (cons false (rep n [true, false] (cons true (cons false (cons true (cons true (cons false
      (cons true (cons false (rep c [true, false] R))))))))))
      = rep (n + 2) [true, false] (cons true (rep (c + 2) [true, false] R)) := by
  conv => rhs; rw [show n + 2 = 1 + (n + 1) by omega, rep_add, rep_add]
  rfl

/-- **Merge, the empty counter directly behind the wall.**  From `C> 1 (10)^(a+2) 0 1 (10)^(c+1) R` the head comes
back with `C> 1 (10)^(a+c+5) R`: the wall takes the counter and gains two. -/
theorem merge_wall (a c : Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (cons false (cons true (rep (c + 1) [true, false] R)))), .C⟩
      ⟨blank, cons true (rep (a + c + 5) [true, false] R), .C⟩ := by
  have h0 := p0 a (cons false (cons true (rep (c + 1) [true, false] R)))
  rw [wall_eq, rot_tf] at h0
  have h1 := tm (cons true (rep (a + 2) [false, true] blank)) (rep c [true, false] R)
  rw [rot_tf] at h1
  have h2 := dx (a + 2) (cons true blank) (cons true (cons false (cons true (cons false (rep c [true, false] R)))))
  have h3 := dW (rep (a + 2) [true, false] (cons true (cons false (cons true (cons false (rep c [true, false] R))))))
  rw [eqW, show a + 2 + c + 3 = a + c + 5 by omega] at h3
  exact (Reach.of_steps h0).trans ((Reach.of_steps h1).trans ((Reach.of_steps h2).trans (Reach.of_steps h3)))

/-- **Merge-overflow, the empty counter directly behind the wall.**  From `C> 1 (10)^(a+2) 0 0 (10)^(c+1)
0 (10)^(c₁+1) ... 0 (10)^(cⱼ+1)` on blank tape the head comes back with
`C> 1 (10)^(a+c+5) 1 (10)^(c₁+1) ... 1 (10)^(cⱼ+1) 1 (10)^1`. -/
theorem merge_overflow_wall (a c : Nat) (cs : List Nat) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (cons false (Z (c :: cs) blank))), .C⟩
      ⟨blank, cons true (rep (a + c + 5) [true, false] (O cs (cons true (cons true (cons false blank))))), .C⟩ := by
  let R0 : Tape := O cs (cons true (cons true (cons false blank)))
  have out := mo_out a c [] cs
  rw [rot_tf] at out
  have h1 := gA (cons true (rep (a + 2) [false, true] blank)) (rep c [true, false] R0)
  rw [rot_tf] at h1
  have h2 := dx (a + 2) (cons true blank) (cons true (cons false (cons true (cons false (rep c [true, false] R0)))))
  have h3 := dW (rep (a + 2) [true, false] (cons true (cons false (cons true (cons false (rep c [true, false] R0))))))
  rw [eqW, show a + 2 + c + 3 = a + c + 5 by omega] at h3
  exact out.trans ((Reach.of_steps h1).trans ((Reach.of_steps h2).trans (Reach.of_steps h3)))

/-- **Merge, left neighbour of one copy.**  From `C> 1 (10)^(a+2) 0 (10)^(b₁+1) ... 0 (10)^(bₖ+1) 0 (10)^(d+2)
0 (10)^1 0 1 (10)^(c+1) R` the head comes back with
`C> 1 (10)^(a+4) 1 (10)^(b₁+1) ... 1 (10)^(bₖ+1) 1 (10)^(d+2) 1 (10)^(c+2) R`. -/
theorem merge_one (a c d : Nat) (bs : List Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [d + 1] ++ [0])
        (cons false (cons true (rep (c + 1) [true, false] R))))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O bs (cons true (rep (d + 2) [true, false]
        (cons true (rep (c + 2) [true, false] R)))))), .C⟩ := by
  let L0 : Tape := rep (a + 2) [false, true] (cons false (cons true blank))
  have h0 := p0 a (Z (bs ++ [d + 1] ++ [0]) (cons false (cons true (rep (c + 1) [true, false] R))))
  have h1 := rpass (bs ++ [d + 1] ++ [0]) L0 (cons false (cons true (rep (c + 1) [true, false] R)))
  rw [Lz_append, Lz_append, rep_ft_succ d] at h1
  have h2 := tm1 (rep d [true, false] (cons true (cons true (cons true (cons true (Lz bs L0)))))) (rep c [true, false] R)
  have h3 := dx d (cons true (cons true (cons true (cons true (Lz bs L0)))))
    (cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep c [true, false] R))))))))
  have h4 := da (Lz bs L0) (rep d [true, false]
    (cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep c [true, false] R)))))))))
  rw [eq1] at h4
  have h5 := lpass bs L0 (cons false (cons true (rep (d + 2) [true, false] (cons true (rep (c + 2) [true, false] R)))))
  rw [Wz_zero bs, rot_tf] at h5
  have h6 := pf a (O bs (cons true (rep (d + 2) [true, false] (cons true (rep (c + 2) [true, false] R)))))
  rw [wall_back] at h6
  exact (Reach.of_steps h0).trans (h1.trans ((Reach.of_steps h2).trans ((Reach.of_steps h3).trans
    ((Reach.of_steps h4).trans (h5.trans (Reach.of_steps h6))))))

/-- **Merge, left neighbour of one copy directly behind the wall.**  From `C> 1 (10)^(a+2) 0 (10)^1 0 1 (10)^(c+1) R`
the head comes back with `C> 1 (10)^(a+4) 1 (10)^(c+2) R`. -/
theorem merge_one_wall (a c : Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z [0]
        (cons false (cons true (rep (c + 1) [true, false] R))))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (cons true (rep (c + 2) [true, false] R))), .C⟩ := by
  have h0 := p0 a (Z [0] (cons false (cons true (rep (c + 1) [true, false] R))))
  have h1 := rpass [0] (rep (a + 2) [false, true] (cons false (cons true blank)))
    (cons false (cons true (rep (c + 1) [true, false] R)))
  rw [wall_eq, rot_tf] at h0 h1
  have h2 := tm1 (cons true (rep (a + 2) [false, true] blank)) (rep c [true, false] R)
  rw [rot_tf] at h2
  have h3 := dx (a + 2) (cons true blank)
    (cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep c [true, false] R))))))))
  have h4 := dW (rep (a + 2) [true, false]
    (cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep c [true, false] R)))))))))
  have e := congrArg (cons true) (eq1 (a + 2) c R)
  rw [e] at h4
  exact (Reach.of_steps h0).trans (h1.trans ((Reach.of_steps h2).trans ((Reach.of_steps h3).trans (Reach.of_steps h4))))

/-- **Merge-overflow, left neighbour of one copy.**  From `C> 1 (10)^(a+2) 0 (10)^(b₁+1) ... 0 (10)^(bₖ+1)
0 (10)^(d+2) 0 (10)^1 0 0 (10)^(c+1) 0 (10)^(c₁+1) ... 0 (10)^(cⱼ+1)` on blank tape the head comes back with
`C> 1 (10)^(a+4) 1 (10)^(b₁+1) ... 1 (10)^(bₖ+1) 1 (10)^(d+2) 1 (10)^(c+2) 1 (10)^(c₁+1) ... 1 (10)^(cⱼ+1) 1 (10)^1`. -/
theorem merge_overflow_one (a c d : Nat) (bs cs : List Nat) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [d + 1] ++ [0]) (cons false (Z (c :: cs) blank)))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O bs (cons true (rep (d + 2) [true, false]
        (cons true (rep (c + 2) [true, false] (O cs (cons true (cons true (cons false blank)))))))))), .C⟩ := by
  let L0 : Tape := rep (a + 2) [false, true] (cons false (cons true blank))
  let R0 : Tape := O cs (cons true (cons true (cons false blank)))
  have out := mo_out a c (bs ++ [d + 1] ++ [0]) cs
  rw [Lz_append, Lz_append, ← wall_eq, rep_ft_succ d] at out
  have h2 := gA1 (rep d [true, false] (cons true (cons true (cons true (cons true (Lz bs L0)))))) (rep c [true, false] R0)
  have h3 := dx d (cons true (cons true (cons true (cons true (Lz bs L0)))))
    (cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep c [true, false] R0))))))))
  have h4 := da (Lz bs L0) (rep d [true, false]
    (cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep c [true, false] R0)))))))))
  rw [eq1] at h4
  have h5 := lpass bs L0 (cons false (cons true (rep (d + 2) [true, false] (cons true (rep (c + 2) [true, false] R0)))))
  rw [Wz_zero bs, rot_tf] at h5
  have h6 := pf a (O bs (cons true (rep (d + 2) [true, false] (cons true (rep (c + 2) [true, false] R0)))))
  rw [wall_back] at h6
  exact out.trans ((Reach.of_steps h2).trans ((Reach.of_steps h3).trans
    ((Reach.of_steps h4).trans (h5.trans (Reach.of_steps h6)))))

/-- **Merge-overflow, left neighbour of one copy directly behind the wall.** -/
theorem merge_overflow_one_wall (a c : Nat) (cs : List Nat) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z [0] (cons false (Z (c :: cs) blank)))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (cons true (rep (c + 2) [true, false]
        (O cs (cons true (cons true (cons false blank))))))), .C⟩ := by
  let R0 : Tape := O cs (cons true (cons true (cons false blank)))
  have out := mo_out a c [0] cs
  rw [rot_tf] at out
  have h2 := gA1 (cons true (rep (a + 2) [false, true] blank)) (rep c [true, false] R0)
  rw [rot_tf] at h2
  have h3 := dx (a + 2) (cons true blank)
    (cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep c [true, false] R0))))))))
  have h4 := dW (rep (a + 2) [true, false]
    (cons true (cons false (cons true (cons true (cons false (cons true (cons false (rep c [true, false] R0)))))))))
  have e := congrArg (cons true) (eq1 (a + 2) c R0)
  rw [e] at h4
  exact out.trans ((Reach.of_steps h2).trans ((Reach.of_steps h3).trans (Reach.of_steps h4)))

/-- **Rebuild, left neighbour of one copy** (and at least three copies in the counter before it).  From
`C> 1 (10)^(a+2) 0 (10)^(b₁+1) ... 0 (10)^(bₖ+1) 0 (10)^(e+3) 0 (10)^1 0 0 (10)^(c+1) W` the head reaches the left
end with the short wall,
`C> 0100 (10)^(a+3) 1 (10)^(b₁+1) ... 1 (10)^(bₖ+1) 1 (10)^(e+2) 1 (10)^2 0 1 (10)^(c+2) Oc`: the counter before
the one of one copy has given a copy, and an empty counter behind a separator 0 is left before `1 (10)^(c+2)`. -/
theorem rebuild_one (a c e : Nat) (bs : List Nat) {W Oc : Tape} (h : RestStep W Oc) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [e + 2] ++ [0])
        (cons false (cons false (rep (c + 1) [true, false] W))))), .C⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 3) [true, false] (O (bs ++ [e + 1])
        (cons true (rep 2 [true, false] (cons false (cons true (rep (c + 2) [true, false] Oc)))))))))), .C⟩ := by
  have out := rebuild_outG a c (bs ++ [e + 2] ++ [0]) W
  rw [Lz_append, Lz_append] at out
  have r := h c (cons true (cons true (cons true (cons true (cons true (rep (e + 2) [false, true] (cons true (cons true
    (cons true (Lz bs (cons false (cons true (rep (a + 2) [false, true] blank)))))))))))))
  have b1 := gB1 (cons true (rep e [false, true] (cons true (cons true (cons true
    (Lz bs (cons false (cons true (rep (a + 2) [false, true] blank)))))))))
    (cons false (rep (c + 1) [true, false] Oc))
  have b2 := lpassL bs (e + 1) (cons true (rep (a + 2) [false, true] blank))
    (cons true (cons true (cons false (cons true (cons false (cons false (cons true (cons true
      (cons false (rep (c + 1) [true, false] Oc))))))))))
  exact out.trans (r.trans ((Reach.of_steps b1).trans (b2.trans (to_short_wall a _))))

/-- **Rebuild, left neighbour of one copy directly behind the wall.**  From `C> 1 (10)^(a+2) 0 (10)^1 0 0 (10)^(c+1) W`
the head reaches the left end with the short wall, `C> 0100 (10)^(a+2) 1 (10)^2 0 1 (10)^(c+2) Oc`: the wall has
given the copy. -/
theorem rebuild_one_wall (a c : Nat) {W Oc : Tape} (h : RestStep W Oc) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z [0]
        (cons false (cons false (rep (c + 1) [true, false] W))))), .C⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 2) [true, false]
        (cons true (rep 2 [true, false] (cons false (cons true (rep (c + 2) [true, false] Oc))))))))), .C⟩ := by
  have out := rebuild_outG a c [0] W
  have r := h c (cons true (cons true (cons true (cons true (cons true
    (cons false (cons true (rep (a + 2) [false, true] blank))))))))
  have b1 := gB1 (cons true (rep (a + 1) [false, true] blank)) (cons false (rep (c + 1) [true, false] Oc))
  have k4 := zl (a + 1) (cons true blank)
    (cons true (cons true (cons false (cons true (cons false (cons false (cons true (cons true
      (cons false (rep (c + 1) [true, false] Oc))))))))))
  rw [← rot_tf] at k4
  have k5 := le (rep (a + 1) [true, false]
    (cons true (cons true (cons false (cons true (cons false (cons false (cons true (cons true
      (cons false (rep (c + 1) [true, false] Oc)))))))))))
  exact out.trans (r.trans ((Reach.of_steps b1).trans ((Reach.of_steps k4).trans (Reach.of_steps k5))))

/-! ## A run of counters of one copy next to the empty counter

The last case: the empty counter has not one but any number of one-copy counters directly on its left.  Coming back
the head crosses such a counter in three steps (`cro`), so all of them can be treated at once.  They stay counters
of one copy, now behind separators 1, except the one next to the gap, which plays the part of `merge_one`,
`merge_overflow_one` and `rebuild_one`. -/

/-- `n` counters of one copy. -/
abbrev ones (n : Nat) : List Nat := List.replicate n 0

theorem Lz_app (xs ys : List Nat) : ∀ L : Tape, Lz (xs ++ ys) L = Lz ys (Lz xs L) := by
  induction xs with
  | nil => intro L; rfl
  | cons b xs ih => intro L; simp only [List.cons_append, Lz, ih]

theorem Lz_ones (n : Nat) : ∀ L : Tape, Lz (ones n) L = rep n [true, true, true] L := by
  induction n with
  | zero => intro L; rfl
  | succ n ih =>
    intro L
    show Lz (ones n) (cons true (cons true (cons true L))) = _
    rw [ih]
    exact rep_app_comm n [true, true, true] L

theorem O_ones (n : Nat) (S : Tape) : O (ones n) S = rep n [true, true, false] S := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cons true (rep 1 [true, false] (O (ones n) S)) = _
    rw [ih]; rfl

theorem rot_ones (n : Nat) (S : Tape) :
    cons true (cons true (rep n [false, true, true] (cons false S)))
      = rep n [true, true, false] (cons true (cons true (cons false S))) :=
  rep_rotate n [true, true] [false, true, true] [true, true, false] rfl (cons false S)

/-- Coming back in A the head crosses counters of one copy. -/
theorem cro (n : Nat) : ∀ (L Y : Tape),
    Reach ⟨rep n [true, true, true] L, cons true Y, .A⟩ ⟨L, cons true (rep n [false, true, true] Y), .A⟩ := by
  induction n with
  | zero => intro L Y; exact Reach.refl _
  | succ n ih =>
    intro L Y
    have h1 : steps 3 ⟨cons true (cons true (cons true (rep n [true, true, true] L))), cons true Y, .A⟩
        = some ⟨rep n [true, true, true] L, cons true (cons false (cons true (cons true Y))), .A⟩ := rfl
    have h2 := ih L (cons false (cons true (cons true Y)))
    have e : rep n [false, true, true] (cons false (cons true (cons true Y)))
        = rep (n + 1) [false, true, true] Y := rep_app_comm n [false, true, true] Y
    rw [e] at h2
    exact (Reach.of_steps h1).trans h2

/-- The gap is closed: back across `m` counters of one copy to the counter (or wall) before them. -/
theorem close_gap (m : Nat) (L Y : Tape) :
    Reach ⟨cons true (rep m [true, true, true] (cons false L)), cons true Y, .A⟩
      ⟨L, cons false (cons true (cons true (rep m [false, true, true] Y))), .D⟩ := by
  have e : cons true (rep m [true, true, true] (cons false L)) = rep m [true, true, true] (cons true (cons false L)) :=
    rep_rotate m [true] [true, true, true] [true, true, true] rfl (cons false L)
  rw [e]
  have h2 : steps 2 ⟨cons true (cons false L), cons true (rep m [false, true, true] Y), .A⟩
      = some ⟨L, cons false (cons true (cons true (rep m [false, true, true] Y))), .D⟩ := rfl
  exact (cro m _ Y).trans (Reach.of_steps h2)

theorem mturn (L Y : Tape) :
    steps 5 ⟨L, cons false (cons false (cons true (cons true (cons false Y)))), .C⟩
      = some ⟨cons true L, cons true (cons false (cons true (cons false Y))), .A⟩ := rfl

theorem moturn (L Y : Tape) :
    steps 4 ⟨cons true (cons true L), cons false (cons false Y), .A⟩
      = some ⟨L, cons true (cons false (cons true (cons false Y))), .A⟩ := rfl

theorem eqO (d c n : Nat) (R : Tape) :
    cons true (cons false (rep d [true, false] (cons true (rep (n + 1) [false, true, true]
      (cons false (cons true (cons false (rep c [true, false] R))))))))
      = rep (d + 2) [true, false] (O (ones n) (cons true (rep (c + 2) [true, false] R))) := by
  have e : cons true (rep (n + 1) [false, true, true] (cons false (cons true (cons false (rep c [true, false] R)))))
      = cons true (cons false (O (ones n) (cons true (rep (c + 2) [true, false] R)))) := by
    rw [O_ones]
    exact congrArg (fun t => cons true (cons false t)) (rot_ones n (cons true (cons false (rep c [true, false] R))))
  rw [e]
  conv => rhs; rw [show d + 2 = 1 + (d + 1) by omega, rep_add, rep_add]
  rfl

/-- The way back after the gap is closed, a counter of `d + 2` copies in front. -/
theorem ones_back (a c d n : Nat) (bs : List Nat) (R : Tape) :
    Reach ⟨cons true (Lz (bs ++ [d + 1] ++ ones (n + 1)) (rep (a + 2) [false, true] (cons false (cons true blank)))),
        cons true (cons false (cons true (cons false (rep c [true, false] R)))), .A⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O bs (cons true (rep (d + 2) [true, false]
        (O (ones n) (cons true (rep (c + 2) [true, false] R))))))), .C⟩ := by
  let L0 : Tape := rep (a + 2) [false, true] (cons false (cons true blank))
  let Q : Tape := O (ones n) (cons true (rep (c + 2) [true, false] R))
  rw [Lz_app, Lz_ones, Lz_append, rep_ft_succ d]
  have h2 := close_gap (n + 1) (rep d [true, false] (cons true (cons true (cons true (cons true (Lz bs L0))))))
    (cons false (cons true (cons false (rep c [true, false] R))))
  have h3 := dx d (cons true (cons true (cons true (cons true (Lz bs L0)))))
    (cons true (rep (n + 1) [false, true, true] (cons false (cons true (cons false (rep c [true, false] R))))))
  have h4 := da (Lz bs L0) (rep d [true, false]
    (cons true (rep (n + 1) [false, true, true] (cons false (cons true (cons false (rep c [true, false] R)))))))
  rw [eqO] at h4
  have h5 := lpass bs L0 (cons false (cons true (rep (d + 2) [true, false] Q)))
  rw [Wz_zero bs, rot_tf] at h5
  have h6 := pf a (O bs (cons true (rep (d + 2) [true, false] Q)))
  rw [wall_back] at h6
  exact h2.trans ((Reach.of_steps h3).trans ((Reach.of_steps h4).trans (h5.trans (Reach.of_steps h6))))

/-- The same with the wall in front. -/
theorem ones_back_wall (a c n : Nat) (R : Tape) :
    Reach ⟨cons true (Lz (ones (n + 1)) (cons false (cons true (rep (a + 2) [false, true] blank)))),
        cons true (cons false (cons true (cons false (rep c [true, false] R)))), .A⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O (ones n) (cons true (rep (c + 2) [true, false] R)))), .C⟩ := by
  rw [Lz_ones, rot_tf]
  have h2 := close_gap (n + 1) (cons true (rep (a + 2) [false, true] blank))
    (cons false (cons true (cons false (rep c [true, false] R))))
  rw [rot_tf] at h2
  have h3 := dx (a + 2) (cons true blank)
    (cons true (rep (n + 1) [false, true, true] (cons false (cons true (cons false (rep c [true, false] R))))))
  have h4 := dW (rep (a + 2) [true, false]
    (cons true (rep (n + 1) [false, true, true] (cons false (cons true (cons false (rep c [true, false] R)))))))
  have e := congrArg (cons true) (eqO (a + 2) c n R)
  rw [e] at h4
  exact h2.trans ((Reach.of_steps h3).trans (Reach.of_steps h4))

theorem merge_out (a c : Nat) (F : List Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z F (cons false (cons true (rep (c + 1) [true, false] R))))), .C⟩
      ⟨cons true (Lz F (rep (a + 2) [false, true] (cons false (cons true blank)))),
        cons true (cons false (cons true (cons false (rep c [true, false] R)))), .A⟩ :=
  (Reach.of_steps (p0 a _)).trans ((rpass F _ _).trans (Reach.of_steps (mturn _ (rep c [true, false] R))))

/-- **Merge, any run of one-copy counters left of the empty one.**  In front of the gap
`..., 0:(d+2), (0:1)^(n+1)`; after the trip `..., 1:(d+2), (1:1)^n, 1:(c+2)`, the wall gains two. -/
theorem merge_ones (a c d n : Nat) (bs : List Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [d + 1] ++ ones (n + 1))
        (cons false (cons true (rep (c + 1) [true, false] R))))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O bs (cons true (rep (d + 2) [true, false]
        (O (ones n) (cons true (rep (c + 2) [true, false] R))))))), .C⟩ :=
  (merge_out a c _ R).trans (ones_back a c d n bs R)

/-- The same with only one-copy counters between the wall and the empty counter. -/
theorem merge_ones_wall (a c n : Nat) (R : Tape) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (ones (n + 1))
        (cons false (cons true (rep (c + 1) [true, false] R))))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O (ones n) (cons true (rep (c + 2) [true, false] R)))), .C⟩ := by
  have h := merge_out a c (ones (n + 1)) R
  have h2 := ones_back_wall a c n R
  rw [← wall_eq] at h2
  exact h.trans h2

/-- **Merge-overflow, any run of one-copy counters left of the empty one.** -/
theorem merge_overflow_ones (a c d n : Nat) (bs cs : List Nat) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [d + 1] ++ ones (n + 1))
        (cons false (Z (c :: cs) blank)))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O bs (cons true (rep (d + 2) [true, false]
        (O (ones n) (cons true (rep (c + 2) [true, false]
          (O cs (cons true (cons true (cons false blank))))))))))), .C⟩ := by
  have out := mo_out a c (bs ++ [d + 1] ++ ones (n + 1)) cs
  rw [← wall_eq] at out
  exact out.trans ((Reach.of_steps (moturn _ _)).trans (ones_back a c d n bs _))

/-- The same with only one-copy counters between the wall and the empty counter. -/
theorem merge_overflow_ones_wall (a c n : Nat) (cs : List Nat) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (ones (n + 1)) (cons false (Z (c :: cs) blank)))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O (ones n) (cons true (rep (c + 2) [true, false]
        (O cs (cons true (cons true (cons false blank)))))))), .C⟩ :=
  (mo_out a c (ones (n + 1)) cs).trans ((Reach.of_steps (moturn _ _)).trans (ones_back_wall a c n _))

/-- The bounce at the gap when the counter before the one-copy counters has two copies. -/
theorem gB3 (x : Bool) (L Y : Tape) :
    steps 24 ⟨cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true
        (cons true (cons true (cons x L))))))))))), cons true Y, .A⟩
      = some ⟨L, cons x (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true
        (cons false (cons false (cons true (cons true Y)))))))))))), .A⟩ := by
  cases x <;> rfl

/-- What stands right of the refilled counter after a rebuild next to `n + 1` one-copy counters. -/
def Rest1 (n c : Nat) (Oc : Tape) : Tape := cons false (O (ones n) (cons true (rep (c + 2) [true, false] Oc)))

theorem rest1_eq (n c : Nat) (Oc : Tape) :
    cons false (cons true (cons true (rep n [false, true, true] (cons false (rep (c + 1) [true, false] Oc)))))
      = Rest1 n c Oc := by
  rw [Rest1, O_ones, rot_ones]; rfl

/-- The way out of the rebuild, the drain step behind the gap, and back to the one-copy counter that stands
first. -/
theorem ones_out (a c n : Nat) (F : List Nat) {W Oc : Tape} (h : RestStep W Oc) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (F ++ ones (n + 1))
        (cons false (cons false (rep (c + 1) [true, false] W))))), .C⟩
      ⟨cons true (cons true (cons true (cons true (cons true (cons true
          (Lz F (cons false (cons true (rep (a + 2) [false, true] blank))))))))),
        cons true (rep n [false, true, true] (cons false (rep (c + 1) [true, false] Oc))), .A⟩ := by
  have out := rebuild_outG a c (F ++ ones (n + 1)) W
  rw [Lz_app, Lz_ones] at out
  let L1 : Tape := Lz F (cons false (cons true (rep (a + 2) [false, true] blank)))
  have r := h c (cons true (cons true (rep (n + 1) [true, true, true] L1)))
  have e : cons true (cons true (cons true (rep (n + 1) [true, true, true] L1)))
      = rep n [true, true, true] (rep 2 [true, true, true] L1) := by
    rw [← rep_add]; rfl
  rw [e] at r
  exact out.trans (r.trans (cro n _ _))

/-- **Rebuild, any run of one-copy counters left of the empty one, at least three copies before them.**  In front of
the gap `..., 0:(e+3), (0:1)^(n+1)`; at the short wall `..., 1:(e+2), 1:2, 0:0, (1:1)^n, 1:(c+2), rest'`. -/
theorem rebuild_ones (a c e n : Nat) (bs : List Nat) {W Oc : Tape} (h : RestStep W Oc) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z ((bs ++ [e + 2]) ++ ones (n + 1))
        (cons false (cons false (rep (c + 1) [true, false] W))))), .C⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 3) [true, false] (O (bs ++ [e + 1])
        (cons true (rep 2 [true, false] (Rest1 n c Oc)))))))), .C⟩ := by
  have out := ones_out a c n (bs ++ [e + 2]) h
  rw [Lz_append] at out
  have b1 := gB1 (cons true (rep e [false, true] (cons true (cons true (cons true
    (Lz bs (cons false (cons true (rep (a + 2) [false, true] blank)))))))))
    (rep n [false, true, true] (cons false (rep (c + 1) [true, false] Oc)))
  rw [rest1_eq] at b1
  have b2 := lpassL bs (e + 1) (cons true (rep (a + 2) [false, true] blank))
    (cons true (cons true (cons false (cons true (cons false (Rest1 n c Oc))))))
  exact out.trans ((Reach.of_steps b1).trans (b2.trans (to_short_wall a _)))

/-- **The same with two copies before the one-copy counters**: `..., 0:2, (0:1)^(n+1)` becomes
`..., 1:1, 1:2, 0:0, (1:1)^n, 1:(c+2), rest'`. -/
theorem rebuild_ones_two (a c n : Nat) (bs : List Nat) {W Oc : Tape} (h : RestStep W Oc) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z ((bs ++ [1]) ++ ones (n + 1))
        (cons false (cons false (rep (c + 1) [true, false] W))))), .C⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 3) [true, false] (O bs
        (cons true (cons true (cons false (cons true (rep 2 [true, false] (Rest1 n c Oc))))))))))), .C⟩ := by
  have out := ones_out a c n (bs ++ [1]) h
  rw [Lz_append] at out
  obtain ⟨x, L, hL, hback⟩ := lpassTop bs (cons true (rep (a + 2) [false, true] blank))
    (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (Rest1 n c Oc)))))))))
  rw [hL] at out
  have b1 := gB3 x L (rep n [false, true, true] (cons false (rep (c + 1) [true, false] Oc)))
  rw [rest1_eq] at b1
  exact out.trans ((Reach.of_steps b1).trans (hback.trans (to_short_wall a _)))

/-- **The same with the wall before the one-copy counters**: the wall gives the copy. -/
theorem rebuild_ones_wall (a c n : Nat) {W Oc : Tape} (h : RestStep W Oc) :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (ones (n + 1))
        (cons false (cons false (rep (c + 1) [true, false] W))))), .C⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 2) [true, false]
        (cons true (rep 2 [true, false] (Rest1 n c Oc))))))), .C⟩ := by
  have out := ones_out a c n [] h
  have b1 := gB1 (cons true (rep (a + 1) [false, true] blank))
    (rep n [false, true, true] (cons false (rep (c + 1) [true, false] Oc)))
  rw [rest1_eq] at b1
  have k4 := zl (a + 1) (cons true blank)
    (cons true (cons true (cons false (cons true (cons false (Rest1 n c Oc))))))
  rw [← rot_tf] at k4
  have k5 := le (rep (a + 1) [true, false] (cons true (cons true (cons false (cons true (cons false (Rest1 n c Oc)))))))
  exact out.trans ((Reach.of_steps b1).trans ((Reach.of_steps k4).trans (Reach.of_steps k5)))

/-! ## Any number of empty counters

The head can meet several empty counters (gaps) on one trip, as long as no two are neighbours.  Going out it only
marks them; what happens to a gap is decided when the head comes back to it, and there are two ways to come back:

* `R1`: in A on a 1, as after a turn at a separator 1.  Then the gap is refilled from its left neighbour.
* `R0`: in A on `0 0`, as after the right end.  Then the gap is closed and its neighbours join.

Refilling a gap sends the head on in the way `R0`, closing it in the way `R1`.  So the gaps are treated alternately,
from the far one to the near one; a gap directly in front of a separator 1 is closed at the turn.  Below, `G` is the
tape from the first counter after a gap on. -/

/-- The part after a gap sends the head back on a 1; it now reads `G'`. -/
def R1 (G G' : Tape) : Prop := ∀ X : Tape, Reach ⟨X, cons false G, .C⟩ ⟨cons true X, cons true (cons false G'), .A⟩

/-- The part after a gap sends the head back on `0 0`; it now reads `1 0 G'`. -/
def R0 (G G' : Tape) : Prop := ∀ X : Tape, Reach ⟨X, cons false G, .C⟩ ⟨cons true X, cons false (cons false G'), .A⟩

theorem cross_c (c : Nat) (X W : Tape) :
    Reach ⟨X, cons false (rep c [true, false] W), .C⟩ ⟨rep c [false, true] X, cons false W, .C⟩ := by
  have h := rx c X (cons false W)
  rw [← rot_ft] at h
  exact Reach.of_steps h

/-- The turn at a separator 1 that has no gap in front of it (`rest_near`, `rest_far`). -/
theorem R1_of_rest (c : Nat) {W Oc : Tape} (h : RestStep W Oc) :
    R1 (rep (c + 1) [true, false] W) (rep (c + 1) [true, false] Oc) := fun X => (cross_c (c + 1) X W).trans (h c X)

/-- The right end. -/
theorem R0_end (c : Nat) (cs : List Nat) :
    R0 (rep (c + 1) [true, false] (Z cs blank)) (rep c [true, false] (O cs (cons true (cons true (cons false blank))))) := by
  intro X
  have h1 := right_end cs (cons true (rep c [false, true] X))
  have h2 := zl c (cons true X) (O cs (cons true (cons true (cons false blank))))
  rw [← rot_tf] at h2
  exact (cross_c (c + 1) X _).trans (h1.trans (Reach.of_steps h2))

/-- Going out over a gap: the head marks it with `11`. -/
theorem mark (cs : List Nat) (L G : Tape) :
    Reach ⟨L, cons false (Z cs (cons false (cons false (cons true (cons false G))))), .C⟩
      ⟨cons true (cons true (Lz cs L)), cons false (cons true (cons false G)), .C⟩ :=
  (rpass cs L _).trans (Reach.of_steps (g0 (Lz cs L) G))

/-- Closing a gap whose left neighbour has `d + 2` copies. -/
theorem close_at (d : Nat) (L Y : Tape) :
    Reach ⟨cons true (rep (d + 1) [false, true] (cons true (cons true (cons true L)))),
        cons true (cons false (cons true (cons false Y))), .A⟩
      ⟨cons true L, cons true (cons false (cons true (rep (d + 3) [true, false] Y))), .A⟩ := by
  have h1 := close_gap 0 (cons true (rep d [false, true] (cons true (cons true (cons true L)))))
    (cons false (cons true (cons false Y)))
  have h2 := dx d (cons true (cons true (cons true (cons true L)))) (cons true (cons false (cons true (cons false Y))))
  rw [← rot_tf] at h2
  have h3 := da L (rep d [true, false] (cons true (cons false (cons true (cons false Y)))))
  have e : cons true (cons false (rep d [true, false] (cons true (cons false (cons true (cons false Y))))))
      = rep (d + 3) [true, false] Y := by
    rw [show d + 3 = 1 + (d + 2) by omega, rep_add, rep_add]; rfl
  rw [e] at h3
  exact h1.trans ((Reach.of_steps h2).trans (Reach.of_steps h3))

/-- The way back over counters behind separators 0 after a gap was closed (or after a turn). -/
theorem rest_home (c : Nat) (cs : List Nat) (X S : Tape) :
    Reach ⟨cons true (Lz cs (rep (c + 1) [false, true] X)), cons true (cons false S), .A⟩
      ⟨cons true X, cons true (cons false (rep (c + 1) [true, false] (O cs S))), .A⟩ := by
  have r3 := lpass cs (rep (c + 1) [false, true] X) (cons false S)
  rw [Wz_zero cs] at r3
  have r4 := ax (c + 1) (cons true X) (cons false (O cs S))
  rw [← rot_tf, ← rot_ft] at r4
  exact r3.trans (Reach.of_steps r4)

/-- A gap with counters `c+1`, `cs` and `d+2` in front, refilled. -/
theorem far_refill (c d : Nat) (cs : List Nat) {G G' : Tape} (h : R1 (cons true (cons false G)) G') :
    R0 (rep (c + 1) [true, false] (Z (cs ++ [d + 2]) (cons false (cons false (cons true (cons false G))))))
      (rep c [true, false] (O (cs ++ [d + 1]) (cons true (rep 2 [true, false] (cons false G'))))) := by
  intro X
  have m := mark (cs ++ [d + 2]) (rep (c + 1) [false, true] X) G
  have r := h (cons true (cons true (Lz (cs ++ [d + 2]) (rep (c + 1) [false, true] X))))
  rw [Lz_append] at m r
  have b1 := gB (rep d [false, true] (cons true (cons true (cons true (Lz cs (rep (c + 1) [false, true] X))))))
    (cons false G')
  have b2 := lpassL cs (d + 1) (cons true (rep c [false, true] X))
    (cons true (cons true (cons false (cons true (cons false (cons false G'))))))
  have b3 := zl c (cons true X) (O (cs ++ [d + 1]) (cons true (rep 2 [true, false] (cons false G'))))
  rw [← rot_tf] at b3
  exact (cross_c (c + 1) X _).trans (m.trans (r.trans ((Reach.of_steps b1).trans (b2.trans (Reach.of_steps b3)))))

/-- A gap with counters `c+1`, `cs` and `d+2` in front, closed. -/
theorem far_close (c d : Nat) (cs : List Nat) {G G' : Tape} (h : R0 (cons true (cons false G)) G') :
    R1 (rep (c + 1) [true, false] (Z (cs ++ [d + 1]) (cons false (cons false (cons true (cons false G))))))
      (rep (c + 1) [true, false] (O cs (cons true (rep (d + 3) [true, false] G')))) := by
  intro X
  have m := mark (cs ++ [d + 1]) (rep (c + 1) [false, true] X) G
  have r := h (cons true (cons true (Lz (cs ++ [d + 1]) (rep (c + 1) [false, true] X))))
  have q := moturn (cons true (Lz (cs ++ [d + 1]) (rep (c + 1) [false, true] X))) G'
  rw [Lz_append] at m r q
  exact (cross_c (c + 1) X _).trans (m.trans (r.trans ((Reach.of_steps q).trans
    ((close_at d _ G').trans (rest_home c cs X _)))))

/-- A gap directly in front of a separator 1, closed at the turn. -/
theorem far_merge (c d : Nat) (cs : List Nat) (Y : Tape) :
    R1 (rep (c + 1) [true, false] (Z (cs ++ [d + 1]) (cons false (cons true (cons true (cons false Y))))))
      (rep (c + 1) [true, false] (O cs (cons true (rep (d + 3) [true, false] Y)))) := by
  intro X
  have m := rpass (cs ++ [d + 1]) (rep (c + 1) [false, true] X) (cons false (cons true (cons true (cons false Y))))
  have q := mturn (Lz (cs ++ [d + 1]) (rep (c + 1) [false, true] X)) Y
  rw [Lz_append] at m q
  exact (cross_c (c + 1) X _).trans (m.trans ((Reach.of_steps q).trans ((close_at d _ Y).trans (rest_home c cs X _))))

/-- The same three when only one counter stands between this gap and the one before. -/
theorem next_refill (d : Nat) {G G' : Tape} (h : R1 (cons true (cons false G)) G') :
    R0 (rep (d + 3) [true, false] (cons false (cons false (cons true (cons false G)))))
      (rep (d + 1) [true, false] (cons true (rep 2 [true, false] (cons false G')))) := by
  intro X
  have m := mark [] (rep (d + 3) [false, true] X) G
  have r := h (cons true (cons true (rep (d + 3) [false, true] X)))
  have b1 := gB (rep (d + 1) [false, true] X) (cons false G')
  have b3 := zl (d + 1) (cons true X) (cons true (rep 2 [true, false] (cons false G')))
  rw [← rot_tf] at b3
  exact (cross_c (d + 3) X _).trans (m.trans (r.trans ((Reach.of_steps b1).trans (Reach.of_steps b3))))

theorem next_home (d : Nat) (X Y : Tape) :
    Reach ⟨cons true (rep (d + 1) [false, true] X), cons true (cons false (cons true (cons false Y))), .A⟩
      ⟨cons true X, cons true (cons false (rep (d + 2) [true, false] Y)), .A⟩ := by
  have h1 := close_gap 0 (cons true (rep d [false, true] X)) (cons false (cons true (cons false Y)))
  have h2 := dx d (cons true X) (cons true (cons false (cons true (cons false Y))))
  rw [← rot_tf] at h2
  have h3 := da2 (cons true X) (rep d [true, false] (cons true (cons false (cons true (cons false Y)))))
  have e : rep d [true, false] (cons true (cons false (cons true (cons false Y)))) = rep (d + 2) [true, false] Y := by
    rw [rep_add]; rfl
  rw [e] at h2 h3
  exact h1.trans ((Reach.of_steps h2).trans (Reach.of_steps h3))

theorem next_close (d : Nat) {G G' : Tape} (h : R0 (cons true (cons false G)) G') :
    R1 (rep (d + 1) [true, false] (cons false (cons false (cons true (cons false G)))))
      (rep (d + 2) [true, false] G') := by
  intro X
  have m := mark [] (rep (d + 1) [false, true] X) G
  have r := h (cons true (cons true (rep (d + 1) [false, true] X)))
  have q := moturn (cons true (rep (d + 1) [false, true] X)) G'
  exact (cross_c (d + 1) X _).trans (m.trans (r.trans ((Reach.of_steps q).trans (next_home d X G'))))

theorem next_merge (d : Nat) (Y : Tape) :
    R1 (rep (d + 1) [true, false] (cons false (cons true (cons true (cons false Y))))) (rep (d + 2) [true, false] Y) := by
  intro X
  exact (cross_c (d + 1) X _).trans ((Reach.of_steps (mturn (rep (d + 1) [false, true] X) Y)).trans (next_home d X Y))

/-- **The trip when the first gap is refilled.**  From `C> 1 (10)^(a+2) 0 (10)^(b₁+1) ... 0 (10)^(bₖ+1) 0 (10)^(d+3)
0 0 G` the head reaches the short wall, `C> 0100 (10)^(a+3) 1 (10)^(b₁+1) ... 1 (10)^(bₖ+1) 1 (10)^(d+2) 1 (10)^2 0 G'`;
`short_wall_any` is the rest of the trip. -/
theorem trip_refill (a d : Nat) (bs : List Nat) {G G' : Tape} (h : R1 (cons true (cons false G)) G') :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [d + 2])
        (cons false (cons false (cons true (cons false G)))))), .C⟩
      ⟨blank, cons false (cons true (cons false (cons false (rep (a + 3) [true, false] (O (bs ++ [d + 1])
        (cons true (rep 2 [true, false] (cons false G')))))))), .C⟩ := by
  have h0 := p0 a (Z (bs ++ [d + 2]) (cons false (cons false (cons true (cons false G)))))
  have m := mark (bs ++ [d + 2]) (rep (a + 2) [false, true] (cons false (cons true blank))) G
  rw [wall_eq] at h0 m
  have r := h (cons true (cons true (Lz (bs ++ [d + 2]) (cons false (cons true (rep (a + 2) [false, true] blank))))))
  rw [Lz_append] at m r
  have b1 := gB (rep d [false, true] (cons true (cons true (cons true
    (Lz bs (cons false (cons true (rep (a + 2) [false, true] blank)))))))) (cons false G')
  have b2 := lpassL bs (d + 1) (cons true (rep (a + 2) [false, true] blank))
    (cons true (cons true (cons false (cons true (cons false (cons false G'))))))
  exact (Reach.of_steps h0).trans (m.trans (r.trans ((Reach.of_steps b1).trans (b2.trans (to_short_wall a _)))))

/-- **The trip when the first gap is closed.**  From `C> 1 (10)^(a+2) 0 (10)^(b₁+1) ... 0 (10)^(bₖ+1) 0 (10)^(d+2)
0 0 G` the head comes back with `C> 1 (10)^(a+4) 1 (10)^(b₁+1) ... 1 (10)^(bₖ+1) 1 (10)^(d+3) G'`. -/
theorem trip_close (a d : Nat) (bs : List Nat) {G G' : Tape} (h : R0 (cons true (cons false G)) G') :
    Reach ⟨blank, cons true (rep (a + 2) [true, false] (Z (bs ++ [d + 1])
        (cons false (cons false (cons true (cons false G)))))), .C⟩
      ⟨blank, cons true (rep (a + 4) [true, false] (O bs (cons true (rep (d + 3) [true, false] G')))), .C⟩ := by
  let L0 : Tape := rep (a + 2) [false, true] (cons false (cons true blank))
  have h0 := p0 a (Z (bs ++ [d + 1]) (cons false (cons false (cons true (cons false G)))))
  have m := mark (bs ++ [d + 1]) L0 G
  have r := h (cons true (cons true (Lz (bs ++ [d + 1]) L0)))
  have q := moturn (cons true (Lz (bs ++ [d + 1]) L0)) G'
  rw [Lz_append] at m r q
  have h5 := lpass bs L0 (cons false (cons true (rep (d + 3) [true, false] G')))
  rw [Wz_zero bs, rot_tf] at h5
  have h6 := pf a (O bs (cons true (rep (d + 3) [true, false] G')))
  rw [wall_back] at h6
  exact (Reach.of_steps h0).trans (m.trans (r.trans ((Reach.of_steps q).trans
    ((close_at d (Lz bs L0) G').trans (h5.trans (Reach.of_steps h6))))))

end H103901
