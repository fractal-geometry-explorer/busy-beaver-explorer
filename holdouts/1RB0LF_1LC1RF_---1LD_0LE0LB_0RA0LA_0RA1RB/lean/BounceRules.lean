import Machine

/-! # 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: the pieces of a bounce

Written by `py/gen_bounce.py` (`bbtools.symtm.prove`); every theorem is a chain of `rfl` steps and shift rules. -/

namespace H140963

open TM

/-- the right end: B turns into D -/
theorem b_end (L : Tape) :
    steps (2) ⟨cons true (cons false (L)), blank, .B⟩ = some ⟨L, cons false (cons true (cons true (blank))), .D⟩ := by
  have h0 : steps 2 ⟨cons true (cons false (L)), blank, .B⟩ = some ⟨L, cons false (cons true (cons true (blank))), .D⟩ := rfl
  exact steps_congr trans (a := 2) (by omega) (h0)

/-- D crosses x^n to the left -/
theorem b_xl (n : Nat) (L R : Tape) :
    steps (7 * n) ⟨rep (n) [true, true, false] (L), cons false (R), .D⟩ = some ⟨L, cons false (rep (n) [true, true, false] (R)), .D⟩ := by
  have c0 : ∀ L R : Tape, steps 7 ⟨app [true, true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [true, true, false] R), .D⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 7) ⟨rep (n) [true, true, false] (L), cons false (R), .D⟩ = some ⟨L, cons false (rep (n) [true, true, false] (R)), .D⟩ :=
    cross_l trans c0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 7) (by omega) (h0)

/-- D crosses z to the left -/
theorem b_zl (L R : Tape) :
    steps (9) ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons false (L))))))), cons false (R), .D⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .D⟩ := by
  have h0 : steps 9 ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons false (L))))))), cons false (R), .D⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .D⟩ := rfl
  exact steps_congr trans (a := 9) (by omega) (h0)

/-- D crosses the word `0 1 1 1` (partial -1) to the left -/
theorem b_ml (L R : Tape) :
    steps (6) ⟨cons true (cons true (cons true (cons false (L)))), cons false (R), .D⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons false (R))))), .D⟩ := by
  have h0 : steps 6 ⟨cons true (cons true (cons true (cons false (L)))), cons false (R), .D⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons false (R))))), .D⟩ := rfl
  exact steps_congr trans (a := 6) (by omega) (h0)

/-- the cursor eats an x -/
theorem b_curx (L R : Tape) :
    steps (13) ⟨cons true (cons false (cons true (cons true (cons false (L))))), cons false (R), .D⟩ = some ⟨cons false (cons true (cons true (cons false (cons true (cons false (L)))))), R, .A⟩ := by
  have h0 : steps 13 ⟨cons true (cons false (cons true (cons true (cons false (L))))), cons false (R), .D⟩ = some ⟨cons false (cons true (cons true (cons false (cons true (cons false (L)))))), R, .A⟩ := rfl
  exact steps_congr trans (a := 13) (by omega) (h0)

/-- the cursor eats a z -/
theorem b_curz (L R : Tape) :
    steps (13) ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))), cons false (R), .D⟩ = some ⟨cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))), R, .A⟩ := by
  have h0 : steps 13 ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))), cons false (R), .D⟩ = some ⟨cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))), R, .A⟩ := rfl
  exact steps_congr trans (a := 13) (by omega) (h0)

/-- A writes back the partial x^p z -/
theorem b_ap (p : Nat) (L R : Tape) :
    steps (5 * p + 11) ⟨cons false (L), rep (p) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (rep (p) [true, true, false] (L))))))))), R, .B⟩ := by
  have c0 : ∀ L R : Tape, steps 5 ⟨app [false] L, app [true, true, false] R, .A⟩ = some ⟨app [false] (app [true, true, false] L), R, .A⟩ := fun _ _ => rfl
  have h0 : steps ((p) * 5) ⟨cons false (L), rep (p) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨cons false (rep (p) [true, true, false] (L)), cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))), .A⟩ :=
    cross_r trans c0 (p) (L) (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))
  have h1 : steps 11 ⟨cons false (rep (p) [true, true, false] (L)), cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))), .A⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (rep (p) [true, true, false] (L))))))))), R, .B⟩ := rfl
  exact steps_congr trans (a := (p) * 5 + (11)) (by omega) (steps_seq trans h0 (h1))

/-- A writes back the partial -1 -/
theorem b_am (L R : Tape) :
    steps (6) ⟨cons false (L), cons true (cons true (cons false (cons false (R)))), .A⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (L))))), R, .B⟩ := by
  have h0 : steps 6 ⟨cons false (L), cons true (cons true (cons false (cons false (R)))), .A⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (L))))), R, .B⟩ := rfl
  exact steps_congr trans (a := 6) (by omega) (h0)

/-- B writes back a block z -/
theorem b_b0 (L R : Tape) :
    steps (15) ⟨cons true (L), cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (L)))))))), R, .B⟩ := by
  have h0 : steps 15 ⟨cons true (L), cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (L)))))))), R, .B⟩ := rfl
  exact steps_congr trans (a := 15) (by omega) (h0)

/-- B writes back a block x z -/
theorem b_b1 (L R : Tape) :
    steps (20) ⟨cons true (L), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (L))))))))))), R, .B⟩ := by
  have h0 : steps 20 ⟨cons true (L), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (L))))))))))), R, .B⟩ := rfl
  exact steps_congr trans (a := 20) (by omega) (h0)

/-- B writes back a block x^(k+2) z -/
theorem b_b2 (k : Nat) (L R : Tape) :
    steps (5 * k + 25) ⟨cons true (L), rep (k + 2) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (k) [true, false, true] (cons true (cons true (cons true (cons false (cons true (L))))))))))))))), R, .B⟩ := by
  have h0 : steps 12 ⟨cons true (L), rep (k + 2) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (L))))), cons true (cons false (rep (k) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))), .B⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons true (cons true (cons false (cons true (L))))), cons true (cons false (rep (k) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (L))))), rep (k) [true, false, true] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))), .B⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (k) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))) = rep (k) [true, false, true] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))) from
      rep_rotate (k) [true, false] [true, true, false] [true, false, true] rfl (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))]
  have c2 : ∀ L R : Tape, steps 5 ⟨app [] L, app [true, false, true] R, .B⟩ = some ⟨app [] (app [true, false, true] L), R, .B⟩ := fun _ _ => rfl
  have h2 : steps ((k) * 5) ⟨cons true (cons true (cons true (cons false (cons true (L))))), rep (k) [true, false, true] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))), .B⟩ = some ⟨rep (k) [true, false, true] (cons true (cons true (cons true (cons false (cons true (L)))))), cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .B⟩ :=
    cross_r trans c2 (k) (cons true (cons true (cons true (cons false (cons true (L)))))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))
  have h3 : steps 13 ⟨rep (k) [true, false, true] (cons true (cons true (cons true (cons false (cons true (L)))))), cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (k) [true, false, true] (cons true (cons true (cons true (cons false (cons true (L))))))))))))))), R, .B⟩ := rfl
  exact steps_congr trans (a := 12 + (0 + ((k) * 5 + (13)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- B at the end of an empty counter -/
theorem b_c0 (L : Tape) :
    steps (2) ⟨cons true (L), cons true (cons true (blank)), .B⟩ = some ⟨cons true (cons true (cons true (L))), blank, .B⟩ := by
  have h0 : steps 2 ⟨cons true (L), cons true (cons true (blank)), .B⟩ = some ⟨cons true (cons true (cons true (L))), blank, .B⟩ := rfl
  exact steps_congr trans (a := 2) (by omega) (h0)

/-- B writes back a counter x -/
theorem b_c1 (L : Tape) :
    steps (15) ⟨cons true (L), cons true (cons true (cons false (cons true (cons true (blank))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (L)))))))), blank, .B⟩ := by
  have h0 : steps 15 ⟨cons true (L), cons true (cons true (cons false (cons true (cons true (blank))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (L)))))))), blank, .B⟩ := rfl
  exact steps_congr trans (a := 15) (by omega) (h0)

/-- B writes back a counter x^(k+2) -/
theorem b_c2 (k : Nat) (L : Tape) :
    steps (5 * k + 20) ⟨cons true (L), rep (k + 2) [true, true, false] (cons true (cons true (blank))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (rep (k) [true, false, true] (cons true (cons true (cons true (cons false (cons true (L)))))))))))), blank, .B⟩ := by
  have h0 : steps 12 ⟨cons true (L), rep (k + 2) [true, true, false] (cons true (cons true (blank))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (L))))), cons true (cons false (rep (k) [true, true, false] (cons true (cons true (blank))))), .B⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons true (cons true (cons false (cons true (L))))), cons true (cons false (rep (k) [true, true, false] (cons true (cons true (blank))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (L))))), rep (k) [true, false, true] (cons true (cons false (cons true (cons true (blank))))), .B⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (k) [true, true, false] (cons true (cons true (blank))))) = rep (k) [true, false, true] (cons true (cons false (cons true (cons true (blank))))) from
      rep_rotate (k) [true, false] [true, true, false] [true, false, true] rfl (cons true (cons true (blank)))]
  have c2 : ∀ L R : Tape, steps 5 ⟨app [] L, app [true, false, true] R, .B⟩ = some ⟨app [] (app [true, false, true] L), R, .B⟩ := fun _ _ => rfl
  have h2 : steps ((k) * 5) ⟨cons true (cons true (cons true (cons false (cons true (L))))), rep (k) [true, false, true] (cons true (cons false (cons true (cons true (blank))))), .B⟩ = some ⟨rep (k) [true, false, true] (cons true (cons true (cons true (cons false (cons true (L)))))), cons true (cons false (cons true (cons true (blank)))), .B⟩ :=
    cross_r trans c2 (k) (cons true (cons true (cons true (cons false (cons true (L)))))) (cons true (cons false (cons true (cons true (blank)))))
  have h3 : steps 8 ⟨rep (k) [true, false, true] (cons true (cons true (cons true (cons false (cons true (L)))))), cons true (cons false (cons true (cons true (blank)))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (rep (k) [true, false, true] (cons true (cons true (cons true (cons false (cons true (L)))))))))))), blank, .B⟩ := rfl
  exact steps_congr trans (a := 12 + (0 + ((k) * 5 + (8)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- a whole bounce with only x right of the cursor, which eats an x -/
theorem b_prex (n : Nat) (L : Tape) :
    steps (12 * n + 21) ⟨cons true (cons false (rep (n) [true, true, false] (cons true (cons false (cons true (cons true (cons false (L)))))))), blank, .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (rep (n) [true, false, true] (cons true (cons false (cons true (cons false (L))))))))))), blank, .B⟩ := by
  have h0 : steps 2 ⟨cons true (cons false (rep (n) [true, true, false] (cons true (cons false (cons true (cons true (cons false (L)))))))), blank, .B⟩ = some ⟨rep (n) [true, true, false] (cons true (cons false (cons true (cons true (cons false (L)))))), cons false (cons true (cons true (blank))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 7 ⟨app [true, true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [true, true, false] R), .D⟩ := fun _ _ => rfl
  have h1 : steps ((n) * 7) ⟨rep (n) [true, true, false] (cons true (cons false (cons true (cons true (cons false (L)))))), cons false (cons true (cons true (blank))), .D⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (L))))), cons false (rep (n) [true, true, false] (cons true (cons true (blank)))), .D⟩ :=
    cross_l trans c1 (n) (cons true (cons false (cons true (cons true (cons false (L)))))) (cons true (cons true (blank)))
  have h2 : steps 11 ⟨cons true (cons false (cons true (cons true (cons false (L))))), cons false (rep (n) [true, true, false] (cons true (cons true (blank)))), .D⟩ = some ⟨cons true (cons false (cons true (cons false (L)))), cons true (cons false (rep (n) [true, true, false] (cons true (cons true (blank))))), .B⟩ := rfl
  have h3 : steps 0 ⟨cons true (cons false (cons true (cons false (L)))), cons true (cons false (rep (n) [true, true, false] (cons true (cons true (blank))))), .B⟩ = some ⟨cons true (cons false (cons true (cons false (L)))), rep (n) [true, false, true] (cons true (cons false (cons true (cons true (blank))))), .B⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (n) [true, true, false] (cons true (cons true (blank))))) = rep (n) [true, false, true] (cons true (cons false (cons true (cons true (blank))))) from
      rep_rotate (n) [true, false] [true, true, false] [true, false, true] rfl (cons true (cons true (blank)))]
  have c4 : ∀ L R : Tape, steps 5 ⟨app [] L, app [true, false, true] R, .B⟩ = some ⟨app [] (app [true, false, true] L), R, .B⟩ := fun _ _ => rfl
  have h4 : steps ((n) * 5) ⟨cons true (cons false (cons true (cons false (L)))), rep (n) [true, false, true] (cons true (cons false (cons true (cons true (blank))))), .B⟩ = some ⟨rep (n) [true, false, true] (cons true (cons false (cons true (cons false (L))))), cons true (cons false (cons true (cons true (blank)))), .B⟩ :=
    cross_r trans c4 (n) (cons true (cons false (cons true (cons false (L))))) (cons true (cons false (cons true (cons true (blank)))))
  have h5 : steps 8 ⟨rep (n) [true, false, true] (cons true (cons false (cons true (cons false (L))))), cons true (cons false (cons true (cons true (blank)))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (rep (n) [true, false, true] (cons true (cons false (cons true (cons false (L))))))))))), blank, .B⟩ := rfl
  exact steps_congr trans (a := 2 + ((n) * 7 + (11 + (0 + ((n) * 5 + (8)))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

/-- a whole bounce with only x right of the cursor, which eats a z -/
theorem b_prez (n : Nat) (L : Tape) :
    steps (12 * n + 21) ⟨cons true (cons false (rep (n) [true, true, false] (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))))), blank, .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (rep (n) [true, false, true] (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))))))))), blank, .B⟩ := by
  have h0 : steps 2 ⟨cons true (cons false (rep (n) [true, true, false] (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))))), blank, .B⟩ = some ⟨rep (n) [true, true, false] (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))), cons false (cons true (cons true (blank))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 7 ⟨app [true, true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [true, true, false] R), .D⟩ := fun _ _ => rfl
  have h1 : steps ((n) * 7) ⟨rep (n) [true, true, false] (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))), cons false (cons true (cons true (blank))), .D⟩ = some ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))), cons false (rep (n) [true, true, false] (cons true (cons true (blank)))), .D⟩ :=
    cross_l trans c1 (n) (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))) (cons true (cons true (blank)))
  have h2 : steps 11 ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))), cons false (rep (n) [true, true, false] (cons true (cons true (blank)))), .D⟩ = some ⟨cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))), cons true (cons false (rep (n) [true, true, false] (cons true (cons true (blank))))), .B⟩ := rfl
  have h3 : steps 0 ⟨cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))), cons true (cons false (rep (n) [true, true, false] (cons true (cons true (blank))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))), rep (n) [true, false, true] (cons true (cons false (cons true (cons true (blank))))), .B⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (n) [true, true, false] (cons true (cons true (blank))))) = rep (n) [true, false, true] (cons true (cons false (cons true (cons true (blank))))) from
      rep_rotate (n) [true, false] [true, true, false] [true, false, true] rfl (cons true (cons true (blank)))]
  have c4 : ∀ L R : Tape, steps 5 ⟨app [] L, app [true, false, true] R, .B⟩ = some ⟨app [] (app [true, false, true] L), R, .B⟩ := fun _ _ => rfl
  have h4 : steps ((n) * 5) ⟨cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))), rep (n) [true, false, true] (cons true (cons false (cons true (cons true (blank))))), .B⟩ = some ⟨rep (n) [true, false, true] (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))), cons true (cons false (cons true (cons true (blank)))), .B⟩ :=
    cross_r trans c4 (n) (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))) (cons true (cons false (cons true (cons true (blank)))))
  have h5 : steps 8 ⟨rep (n) [true, false, true] (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))), cons true (cons false (cons true (cons true (blank)))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (rep (n) [true, false, true] (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))))))))), blank, .B⟩ := rfl
  exact steps_congr trans (a := 2 + ((n) * 7 + (11 + (0 + ((n) * 5 + (8)))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

/-- the start of a reset: after the right sweep B meets the last digit, 1 -/
theorem b_rstart (L : Tape) :
    steps (16) ⟨cons true (L), cons true (cons false (cons false (cons true (cons true (blank))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (L))))))))), blank, .B⟩ := by
  have h0 : steps 16 ⟨cons true (L), cons true (cons false (cons false (cons true (cons true (blank))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (L))))))))), blank, .B⟩ := rfl
  exact steps_congr trans (a := 16) (by omega) (h0)

/-- the end of a reset: D reaches the left end -/
theorem b_lend (R : Tape) :
    steps (5) ⟨cons true (cons false (blank)), cons false (R), .D⟩ = some ⟨blank, cons false (cons true (cons true (cons false (R)))), .D⟩ := by
  have h0 : steps 5 ⟨cons true (cons false (blank)), cons false (R), .D⟩ = some ⟨blank, cons false (cons true (cons true (cons false (R)))), .D⟩ := rfl
  exact steps_congr trans (a := 5) (by omega) (h0)

/-- after the counter ran out: a new cursor starts in the digit left of `0 1 1 1` -/
theorem b_restart (L : Tape) :
    steps (11) ⟨cons true (cons true (cons true (cons false (cons true (L))))), blank, .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))), blank, .B⟩ := by
  have h0 : steps 11 ⟨cons true (cons true (cons true (cons false (cons true (L))))), blank, .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))), blank, .B⟩ := rfl
  exact steps_congr trans (a := 11) (by omega) (h0)

/-- the cursor meets an old cursor `0 1` (a park) with x^r and a z left of it, and eats them all -/
theorem b_curP (r : Nat) (L R : Tape) :
    steps (8 * r + 21) ⟨cons true (cons false (cons true (cons false (rep (r) [true, true, false] (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))))), cons false (R), .D⟩ = some ⟨cons false (cons true (cons true (cons false (rep (r) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (L))))))))))))), R, .A⟩ := by
  have h0 : steps 4 ⟨cons true (cons false (cons true (cons false (rep (r) [true, true, false] (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))))), cons false (R), .D⟩ = some ⟨cons true (cons false (rep (r) [true, true, false] (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))), cons true (cons true (cons false (R))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons false (rep (r) [true, true, false] (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))), cons true (cons true (cons false (R))), .C⟩ = some ⟨rep (r) [true, false, true] (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))), cons true (cons true (cons false (R))), .C⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (r) [true, true, false] (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))) = rep (r) [true, false, true] (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))) from
      rep_rotate (r) [true, false] [true, true, false] [true, false, true] rfl (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))]
  have c2 : ∀ L R : Tape, steps 3 ⟨app [true, false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false, true] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((r) * 3) ⟨rep (r) [true, false, true] (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))), cons true (cons true (cons false (R))), .C⟩ = some ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))), cons true (rep (r) [true, false, true] (cons true (cons false (R)))), .C⟩ :=
    cross_l trans c2 (r) (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))) (cons true (cons false (R)))
  have h3 : steps 11 ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (L))))))))), cons true (rep (r) [true, false, true] (cons true (cons false (R)))), .C⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (L)))))))), cons false (cons true (rep (r) [true, false, true] (cons true (cons false (R))))), .F⟩ := rfl
  have h4 : steps 0 ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (L)))))))), cons false (cons true (rep (r) [true, false, true] (cons true (cons false (R))))), .F⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (L)))))))), rep (r) [false, true, true] (cons false (cons true (cons true (cons false (R))))), .F⟩ := by
    simp only [steps_zero, show cons false (cons true (rep (r) [true, false, true] (cons true (cons false (R))))) = rep (r) [false, true, true] (cons false (cons true (cons true (cons false (R))))) from
      rep_rotate (r) [false, true] [true, false, true] [false, true, true] rfl (cons true (cons false (R)))]
  have c5 : ∀ L R : Tape, steps 5 ⟨app [] L, app [false, true, true] R, .F⟩ = some ⟨app [] (app [true, true, false] L), R, .F⟩ := fun _ _ => rfl
  have h5 : steps ((r) * 5) ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (L)))))))), rep (r) [false, true, true] (cons false (cons true (cons true (cons false (R))))), .F⟩ = some ⟨rep (r) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (L))))))))), cons false (cons true (cons true (cons false (R)))), .F⟩ :=
    cross_r trans c5 (r) (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (L))))))))) (cons false (cons true (cons true (cons false (R)))))
  have h6 : steps 6 ⟨rep (r) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (L))))))))), cons false (cons true (cons true (cons false (R)))), .F⟩ = some ⟨cons false (cons true (cons true (cons false (rep (r) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (L))))))))))))), R, .A⟩ := rfl
  exact steps_congr trans (a := 4 + (0 + ((r) * 3 + (11 + (0 + ((r) * 5 + (6))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- the cursor meets an old cursor with the partial -1, `0 1 0 1 1 1`, and eats it -/
theorem b_curPm (L R : Tape) :
    steps (13) ⟨cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))), cons false (R), .D⟩ = some ⟨cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (L))))))))), R, .A⟩ := by
  have h0 : steps 13 ⟨cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))), cons false (R), .D⟩ = some ⟨cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (L))))))))), R, .A⟩ := rfl
  exact steps_congr trans (a := 13) (by omega) (h0)

/-- D passes a park right next to the cursor and the older park under it (two old cursors with x^r between) -/
theorem b_pass (r : Nat) (L R : Tape) :
    steps (3 * r + 8) ⟨cons true (cons false (cons true (cons false (rep (r) [true, true, false] (cons true (cons false (L))))))), cons false (R), .D⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons true (rep (r) [true, false, true] (cons true (cons false (R)))))))), .D⟩ := by
  have h0 : steps 4 ⟨cons true (cons false (cons true (cons false (rep (r) [true, true, false] (cons true (cons false (L))))))), cons false (R), .D⟩ = some ⟨cons true (cons false (rep (r) [true, true, false] (cons true (cons false (L))))), cons true (cons true (cons false (R))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons false (rep (r) [true, true, false] (cons true (cons false (L))))), cons true (cons true (cons false (R))), .C⟩ = some ⟨rep (r) [true, false, true] (cons true (cons false (cons true (cons false (L))))), cons true (cons true (cons false (R))), .C⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (r) [true, true, false] (cons true (cons false (L))))) = rep (r) [true, false, true] (cons true (cons false (cons true (cons false (L))))) from
      rep_rotate (r) [true, false] [true, true, false] [true, false, true] rfl (cons true (cons false (L)))]
  have c2 : ∀ L R : Tape, steps 3 ⟨app [true, false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false, true] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((r) * 3) ⟨rep (r) [true, false, true] (cons true (cons false (cons true (cons false (L))))), cons true (cons true (cons false (R))), .C⟩ = some ⟨cons true (cons false (cons true (cons false (L)))), cons true (rep (r) [true, false, true] (cons true (cons false (R)))), .C⟩ :=
    cross_l trans c2 (r) (cons true (cons false (cons true (cons false (L))))) (cons true (cons false (R)))
  have h3 : steps 4 ⟨cons true (cons false (cons true (cons false (L)))), cons true (rep (r) [true, false, true] (cons true (cons false (R)))), .C⟩ = some ⟨L, cons false (cons true (cons true (cons false (cons true (rep (r) [true, false, true] (cons true (cons false (R)))))))), .D⟩ := rfl
  exact steps_congr trans (a := 4 + (0 + ((r) * 3 + (4)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

end H140963
