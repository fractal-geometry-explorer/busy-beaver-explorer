import Rules

/-! # Pieces of the stack model: the turns inside a word

Written by `py/nest43.py pieces` (`bbtools.symtm.prove`); do not edit by hand.  Every statement holds for every `k` and all
tapes `L`, `R`.  The suffix names the junction right of the head (`J` in `Nest.lean`): `a` is `1 1 0`, `b` is `1 0`, `c` is `0`.
`iw_`, `ir_`, `iz_` are the cases 2, 1, 0 mod 3 of the 1s left of the head, `ie_` is the case of no 1s. -/

namespace H65352

open TM

set_option linter.unusedVariables false

theorem iw_a (k : Nat) (L R : Tape) :
    steps (3 * k + 3) ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons true (cons true (cons false (R))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons false (rep (k) [false, true, false] (cons true (cons false (R))))))), .B⟩ := by
  have hn : 0 + ((k) * 3 + (3)) = 3 * k + 3 := by omega
  have h0 : steps 0 ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons true (cons true (cons false (R))), .B⟩ = some ⟨rep (k) [true, true, true] (cons true (cons true (cons false (L)))), cons true (cons true (cons false (R))), .B⟩ := by
    simp only [steps_zero, show cons true (cons true (rep (k) [true, true, true] (cons false (L)))) = rep (k) [true, true, true] (cons true (cons true (cons false (L)))) from
      rep_rotate (k) [true, true] [true, true, true] [true, true, true] rfl (cons false (L))]
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [false, true, false] R), .B⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨rep n [true, true, true] L, (cons true (R)), .B⟩ = some ⟨L, (cons true (rep n [false, true, false] R)), .B⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((k) * 3) ⟨rep (k) [true, true, true] (cons true (cons true (cons false (L)))), cons true (cons true (cons false (R))), .B⟩ = some ⟨cons true (cons true (cons false (L))), cons true (rep (k) [false, true, false] (cons true (cons false (R)))), .B⟩ :=
    g1 (k) (cons true (cons true (cons false (L)))) (cons true (cons false (R)))
  have h2 : steps 3 ⟨cons true (cons true (cons false (L))), cons true (rep (k) [false, true, false] (cons true (cons false (R)))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons false (rep (k) [false, true, false] (cons true (cons false (R))))))), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

theorem ir_a (k : Nat) (L R : Tape) :
    steps (6 * k + 5) ⟨cons true (rep (k) [true, true, true] (cons false (L))), cons true (cons true (cons false (R))), .B⟩ = some ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons true (cons false (R)), .B⟩ := by
  have hn : 0 + ((k) * 3 + (3 + (0 + ((k) * 3 + (2))))) = 6 * k + 5 := by omega
  have h0 : steps 0 ⟨cons true (rep (k) [true, true, true] (cons false (L))), cons true (cons true (cons false (R))), .B⟩ = some ⟨rep (k) [true, true, true] (cons true (cons false (L))), cons true (cons true (cons false (R))), .B⟩ := by
    simp only [steps_zero, show cons true (rep (k) [true, true, true] (cons false (L))) = rep (k) [true, true, true] (cons true (cons false (L))) from
      rep_rotate (k) [true] [true, true, true] [true, true, true] rfl (cons false (L))]
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [false, true, false] R), .B⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨rep n [true, true, true] L, (cons true (R)), .B⟩ = some ⟨L, (cons true (rep n [false, true, false] R)), .B⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((k) * 3) ⟨rep (k) [true, true, true] (cons true (cons false (L))), cons true (cons true (cons false (R))), .B⟩ = some ⟨cons true (cons false (L)), cons true (rep (k) [false, true, false] (cons true (cons false (R)))), .B⟩ :=
    g1 (k) (cons true (cons false (L))) (cons true (cons false (R)))
  have h2 : steps 3 ⟨cons true (cons false (L)), cons true (rep (k) [false, true, false] (cons true (cons false (R)))), .B⟩ = some ⟨cons false (L), cons true (cons false (rep (k) [false, true, false] (cons true (cons false (R))))), .C⟩ := rfl
  have h3 : steps 0 ⟨cons false (L), cons true (cons false (rep (k) [false, true, false] (cons true (cons false (R))))), .C⟩ = some ⟨cons false (L), rep (k) [true, false, false] (cons true (cons false (cons true (cons false (R))))), .C⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (k) [false, true, false] (cons true (cons false (R))))) = rep (k) [true, false, false] (cons true (cons false (cons true (cons false (R))))) from
      rep_rotate (k) [true, false] [false, true, false] [true, false, false] rfl (cons true (cons false (R)))]
  have c4 : ∀ L R : Tape, steps 3 ⟨app [] L, app [true, false, false] R, .C⟩ = some ⟨app [] (app [true, true, true] L), R, .C⟩ := fun _ _ => rfl
  have g4 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨(L), rep n [true, false, false] R, .C⟩ = some ⟨(rep n [true, true, true] L), R, .C⟩ := fun n => cross_r trans c4 n
  have h4 : steps ((k) * 3) ⟨cons false (L), rep (k) [true, false, false] (cons true (cons false (cons true (cons false (R))))), .C⟩ = some ⟨rep (k) [true, true, true] (cons false (L)), cons true (cons false (cons true (cons false (R)))), .C⟩ :=
    g4 (k) (cons false (L)) (cons true (cons false (cons true (cons false (R)))))
  have h5 : steps 2 ⟨rep (k) [true, true, true] (cons false (L)), cons true (cons false (cons true (cons false (R)))), .C⟩ = some ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons true (cons false (R)), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

theorem iz_a (k : Nat) (L R : Tape) :
    steps (6 * k + 11) ⟨rep (k + 1) [true, true, true] (cons false (L)), cons true (cons true (cons false (R))), .B⟩ = some ⟨rep (k) [true, true, true] (cons false (cons true (cons true (cons true (cons true (L)))))), cons true (cons false (R)), .B⟩ := by
  have hn : (k + 1) * 3 + (8 + ((k) * 3)) = 6 * k + 11 := by omega
  have c0 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [false, true, false] R), .B⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨rep n [true, true, true] L, (cons true (R)), .B⟩ = some ⟨L, (cons true (rep n [false, true, false] R)), .B⟩ := fun n => cross_l trans c0 n
  have h0 : steps ((k + 1) * 3) ⟨rep (k + 1) [true, true, true] (cons false (L)), cons true (cons true (cons false (R))), .B⟩ = some ⟨cons false (L), cons true (rep (k + 1) [false, true, false] (cons true (cons false (R)))), .B⟩ :=
    g0 (k + 1) (cons false (L)) (cons true (cons false (R)))
  have h1 : steps 8 ⟨cons false (L), cons true (rep (k + 1) [false, true, false] (cons true (cons false (R)))), .B⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (L))))), rep (k) [false, true, false] (cons true (cons false (R))), .B⟩ := rfl
  have c2 : ∀ L R : Tape, steps 3 ⟨app [] L, app [false, true, false] R, .B⟩ = some ⟨app [] (app [true, true, true] L), R, .B⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨(L), rep n [false, true, false] R, .B⟩ = some ⟨(rep n [true, true, true] L), R, .B⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((k) * 3) ⟨cons false (cons true (cons true (cons true (cons true (L))))), rep (k) [false, true, false] (cons true (cons false (R))), .B⟩ = some ⟨rep (k) [true, true, true] (cons false (cons true (cons true (cons true (cons true (L)))))), cons true (cons false (R)), .B⟩ :=
    g2 (k) (cons false (cons true (cons true (cons true (cons true (L)))))) (cons true (cons false (R)))
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

theorem iw_b (k : Nat) (L R : Tape) :
    steps (3 * k + 3) ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons true (cons false (R)), .B⟩ = some ⟨L, cons false (cons false (cons true (cons false (rep (k) [false, true, false] (cons false (R)))))), .B⟩ := by
  have hn : 0 + ((k) * 3 + (3)) = 3 * k + 3 := by omega
  have h0 : steps 0 ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons true (cons false (R)), .B⟩ = some ⟨rep (k) [true, true, true] (cons true (cons true (cons false (L)))), cons true (cons false (R)), .B⟩ := by
    simp only [steps_zero, show cons true (cons true (rep (k) [true, true, true] (cons false (L)))) = rep (k) [true, true, true] (cons true (cons true (cons false (L)))) from
      rep_rotate (k) [true, true] [true, true, true] [true, true, true] rfl (cons false (L))]
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [false, true, false] R), .B⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨rep n [true, true, true] L, (cons true (R)), .B⟩ = some ⟨L, (cons true (rep n [false, true, false] R)), .B⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((k) * 3) ⟨rep (k) [true, true, true] (cons true (cons true (cons false (L)))), cons true (cons false (R)), .B⟩ = some ⟨cons true (cons true (cons false (L))), cons true (rep (k) [false, true, false] (cons false (R))), .B⟩ :=
    g1 (k) (cons true (cons true (cons false (L)))) (cons false (R))
  have h2 : steps 3 ⟨cons true (cons true (cons false (L))), cons true (rep (k) [false, true, false] (cons false (R))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons false (rep (k) [false, true, false] (cons false (R)))))), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

theorem ir_b (k : Nat) (L R : Tape) :
    steps (6 * k + 5) ⟨cons true (rep (k) [true, true, true] (cons false (L))), cons true (cons false (R)), .B⟩ = some ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons false (R), .B⟩ := by
  have hn : 0 + ((k) * 3 + (3 + (0 + ((k) * 3 + (2))))) = 6 * k + 5 := by omega
  have h0 : steps 0 ⟨cons true (rep (k) [true, true, true] (cons false (L))), cons true (cons false (R)), .B⟩ = some ⟨rep (k) [true, true, true] (cons true (cons false (L))), cons true (cons false (R)), .B⟩ := by
    simp only [steps_zero, show cons true (rep (k) [true, true, true] (cons false (L))) = rep (k) [true, true, true] (cons true (cons false (L))) from
      rep_rotate (k) [true] [true, true, true] [true, true, true] rfl (cons false (L))]
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [false, true, false] R), .B⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨rep n [true, true, true] L, (cons true (R)), .B⟩ = some ⟨L, (cons true (rep n [false, true, false] R)), .B⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((k) * 3) ⟨rep (k) [true, true, true] (cons true (cons false (L))), cons true (cons false (R)), .B⟩ = some ⟨cons true (cons false (L)), cons true (rep (k) [false, true, false] (cons false (R))), .B⟩ :=
    g1 (k) (cons true (cons false (L))) (cons false (R))
  have h2 : steps 3 ⟨cons true (cons false (L)), cons true (rep (k) [false, true, false] (cons false (R))), .B⟩ = some ⟨cons false (L), cons true (cons false (rep (k) [false, true, false] (cons false (R)))), .C⟩ := rfl
  have h3 : steps 0 ⟨cons false (L), cons true (cons false (rep (k) [false, true, false] (cons false (R)))), .C⟩ = some ⟨cons false (L), rep (k) [true, false, false] (cons true (cons false (cons false (R)))), .C⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (k) [false, true, false] (cons false (R)))) = rep (k) [true, false, false] (cons true (cons false (cons false (R)))) from
      rep_rotate (k) [true, false] [false, true, false] [true, false, false] rfl (cons false (R))]
  have c4 : ∀ L R : Tape, steps 3 ⟨app [] L, app [true, false, false] R, .C⟩ = some ⟨app [] (app [true, true, true] L), R, .C⟩ := fun _ _ => rfl
  have g4 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨(L), rep n [true, false, false] R, .C⟩ = some ⟨(rep n [true, true, true] L), R, .C⟩ := fun n => cross_r trans c4 n
  have h4 : steps ((k) * 3) ⟨cons false (L), rep (k) [true, false, false] (cons true (cons false (cons false (R)))), .C⟩ = some ⟨rep (k) [true, true, true] (cons false (L)), cons true (cons false (cons false (R))), .C⟩ :=
    g4 (k) (cons false (L)) (cons true (cons false (cons false (R))))
  have h5 : steps 2 ⟨rep (k) [true, true, true] (cons false (L)), cons true (cons false (cons false (R))), .C⟩ = some ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons false (R), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

theorem iz_b (k : Nat) (L R : Tape) :
    steps (6 * k + 11) ⟨rep (k + 1) [true, true, true] (cons false (L)), cons true (cons false (R)), .B⟩ = some ⟨rep (k) [true, true, true] (cons false (cons true (cons true (cons true (cons true (L)))))), cons false (R), .B⟩ := by
  have hn : (k + 1) * 3 + (8 + ((k) * 3)) = 6 * k + 11 := by omega
  have c0 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [false, true, false] R), .B⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨rep n [true, true, true] L, (cons true (R)), .B⟩ = some ⟨L, (cons true (rep n [false, true, false] R)), .B⟩ := fun n => cross_l trans c0 n
  have h0 : steps ((k + 1) * 3) ⟨rep (k + 1) [true, true, true] (cons false (L)), cons true (cons false (R)), .B⟩ = some ⟨cons false (L), cons true (rep (k + 1) [false, true, false] (cons false (R))), .B⟩ :=
    g0 (k + 1) (cons false (L)) (cons false (R))
  have h1 : steps 8 ⟨cons false (L), cons true (rep (k + 1) [false, true, false] (cons false (R))), .B⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (L))))), rep (k) [false, true, false] (cons false (R)), .B⟩ := rfl
  have c2 : ∀ L R : Tape, steps 3 ⟨app [] L, app [false, true, false] R, .B⟩ = some ⟨app [] (app [true, true, true] L), R, .B⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨(L), rep n [false, true, false] R, .B⟩ = some ⟨(rep n [true, true, true] L), R, .B⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((k) * 3) ⟨cons false (cons true (cons true (cons true (cons true (L))))), rep (k) [false, true, false] (cons false (R)), .B⟩ = some ⟨rep (k) [true, true, true] (cons false (cons true (cons true (cons true (cons true (L)))))), cons false (R), .B⟩ :=
    g2 (k) (cons false (cons true (cons true (cons true (cons true (L)))))) (cons false (R))
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

theorem iw_c (k : Nat) (L R : Tape) :
    steps (3 * k + 5) ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons false (cons false (cons true (cons false (R)))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons false (rep (k) [false, true, false] (cons true (cons true (cons false (R)))))))), .B⟩ := by
  have hn : 2 + (0 + ((k) * 3 + (3))) = 3 * k + 5 := by omega
  have h0 : steps 2 ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons false (cons false (cons true (cons false (R)))), .B⟩ = some ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons true (cons true (cons true (cons false (R)))), .B⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons true (cons true (cons true (cons false (R)))), .B⟩ = some ⟨rep (k) [true, true, true] (cons true (cons true (cons false (L)))), cons true (cons true (cons true (cons false (R)))), .B⟩ := by
    simp only [steps_zero, show cons true (cons true (rep (k) [true, true, true] (cons false (L)))) = rep (k) [true, true, true] (cons true (cons true (cons false (L)))) from
      rep_rotate (k) [true, true] [true, true, true] [true, true, true] rfl (cons false (L))]
  have c2 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [false, true, false] R), .B⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨rep n [true, true, true] L, (cons true (R)), .B⟩ = some ⟨L, (cons true (rep n [false, true, false] R)), .B⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((k) * 3) ⟨rep (k) [true, true, true] (cons true (cons true (cons false (L)))), cons true (cons true (cons true (cons false (R)))), .B⟩ = some ⟨cons true (cons true (cons false (L))), cons true (rep (k) [false, true, false] (cons true (cons true (cons false (R))))), .B⟩ :=
    g2 (k) (cons true (cons true (cons false (L)))) (cons true (cons true (cons false (R))))
  have h3 : steps 3 ⟨cons true (cons true (cons false (L))), cons true (rep (k) [false, true, false] (cons true (cons true (cons false (R))))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons false (rep (k) [false, true, false] (cons true (cons true (cons false (R)))))))), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

theorem ir_c (k : Nat) (L R : Tape) :
    steps (6 * k + 7) ⟨cons true (rep (k) [true, true, true] (cons false (L))), cons false (cons false (cons true (cons false (R)))), .B⟩ = some ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons true (cons true (cons false (R))), .B⟩ := by
  have hn : 2 + (0 + ((k) * 3 + (3 + (0 + ((k) * 3 + (2)))))) = 6 * k + 7 := by omega
  have h0 : steps 2 ⟨cons true (rep (k) [true, true, true] (cons false (L))), cons false (cons false (cons true (cons false (R)))), .B⟩ = some ⟨cons true (rep (k) [true, true, true] (cons false (L))), cons true (cons true (cons true (cons false (R)))), .B⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (k) [true, true, true] (cons false (L))), cons true (cons true (cons true (cons false (R)))), .B⟩ = some ⟨rep (k) [true, true, true] (cons true (cons false (L))), cons true (cons true (cons true (cons false (R)))), .B⟩ := by
    simp only [steps_zero, show cons true (rep (k) [true, true, true] (cons false (L))) = rep (k) [true, true, true] (cons true (cons false (L))) from
      rep_rotate (k) [true] [true, true, true] [true, true, true] rfl (cons false (L))]
  have c2 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [false, true, false] R), .B⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨rep n [true, true, true] L, (cons true (R)), .B⟩ = some ⟨L, (cons true (rep n [false, true, false] R)), .B⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((k) * 3) ⟨rep (k) [true, true, true] (cons true (cons false (L))), cons true (cons true (cons true (cons false (R)))), .B⟩ = some ⟨cons true (cons false (L)), cons true (rep (k) [false, true, false] (cons true (cons true (cons false (R))))), .B⟩ :=
    g2 (k) (cons true (cons false (L))) (cons true (cons true (cons false (R))))
  have h3 : steps 3 ⟨cons true (cons false (L)), cons true (rep (k) [false, true, false] (cons true (cons true (cons false (R))))), .B⟩ = some ⟨cons false (L), cons true (cons false (rep (k) [false, true, false] (cons true (cons true (cons false (R)))))), .C⟩ := rfl
  have h4 : steps 0 ⟨cons false (L), cons true (cons false (rep (k) [false, true, false] (cons true (cons true (cons false (R)))))), .C⟩ = some ⟨cons false (L), rep (k) [true, false, false] (cons true (cons false (cons true (cons true (cons false (R)))))), .C⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (k) [false, true, false] (cons true (cons true (cons false (R)))))) = rep (k) [true, false, false] (cons true (cons false (cons true (cons true (cons false (R)))))) from
      rep_rotate (k) [true, false] [false, true, false] [true, false, false] rfl (cons true (cons true (cons false (R))))]
  have c5 : ∀ L R : Tape, steps 3 ⟨app [] L, app [true, false, false] R, .C⟩ = some ⟨app [] (app [true, true, true] L), R, .C⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨(L), rep n [true, false, false] R, .C⟩ = some ⟨(rep n [true, true, true] L), R, .C⟩ := fun n => cross_r trans c5 n
  have h5 : steps ((k) * 3) ⟨cons false (L), rep (k) [true, false, false] (cons true (cons false (cons true (cons true (cons false (R)))))), .C⟩ = some ⟨rep (k) [true, true, true] (cons false (L)), cons true (cons false (cons true (cons true (cons false (R))))), .C⟩ :=
    g5 (k) (cons false (L)) (cons true (cons false (cons true (cons true (cons false (R))))))
  have h6 : steps 2 ⟨rep (k) [true, true, true] (cons false (L)), cons true (cons false (cons true (cons true (cons false (R))))), .C⟩ = some ⟨cons true (cons true (rep (k) [true, true, true] (cons false (L)))), cons true (cons true (cons false (R))), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

theorem iz_c (k : Nat) (L R : Tape) :
    steps (6 * k + 13) ⟨rep (k + 1) [true, true, true] (cons false (L)), cons false (cons false (cons true (cons false (R)))), .B⟩ = some ⟨rep (k) [true, true, true] (cons false (cons true (cons true (cons true (cons true (L)))))), cons true (cons true (cons false (R))), .B⟩ := by
  have hn : 2 + ((k + 1) * 3 + (8 + ((k) * 3))) = 6 * k + 13 := by omega
  have h0 : steps 2 ⟨rep (k + 1) [true, true, true] (cons false (L)), cons false (cons false (cons true (cons false (R)))), .B⟩ = some ⟨rep (k + 1) [true, true, true] (cons false (L)), cons true (cons true (cons true (cons false (R)))), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [false, true, false] R), .B⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨rep n [true, true, true] L, (cons true (R)), .B⟩ = some ⟨L, (cons true (rep n [false, true, false] R)), .B⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((k + 1) * 3) ⟨rep (k + 1) [true, true, true] (cons false (L)), cons true (cons true (cons true (cons false (R)))), .B⟩ = some ⟨cons false (L), cons true (rep (k + 1) [false, true, false] (cons true (cons true (cons false (R))))), .B⟩ :=
    g1 (k + 1) (cons false (L)) (cons true (cons true (cons false (R))))
  have h2 : steps 8 ⟨cons false (L), cons true (rep (k + 1) [false, true, false] (cons true (cons true (cons false (R))))), .B⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (L))))), rep (k) [false, true, false] (cons true (cons true (cons false (R)))), .B⟩ := rfl
  have c3 : ∀ L R : Tape, steps 3 ⟨app [] L, app [false, true, false] R, .B⟩ = some ⟨app [] (app [true, true, true] L), R, .B⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 3) ⟨(L), rep n [false, true, false] R, .B⟩ = some ⟨(rep n [true, true, true] L), R, .B⟩ := fun n => cross_r trans c3 n
  have h3 : steps ((k) * 3) ⟨cons false (cons true (cons true (cons true (cons true (L))))), rep (k) [false, true, false] (cons true (cons true (cons false (R)))), .B⟩ = some ⟨rep (k) [true, true, true] (cons false (cons true (cons true (cons true (cons true (L)))))), cons true (cons true (cons false (R))), .B⟩ :=
    g3 (k) (cons false (cons true (cons true (cons true (cons true (L)))))) (cons true (cons true (cons false (R))))
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

theorem ie_a (L R : Tape) :
    steps (5) ⟨cons false (L), cons true (cons true (cons false (R))), .B⟩ = some ⟨cons true (cons true (cons false (cons true (L)))), R, .B⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨cons false (L), cons true (cons true (cons false (R))), .B⟩ = some ⟨cons true (cons true (cons false (cons true (L)))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

theorem ie_b (L R : Tape) :
    steps (7) ⟨cons false (L), cons true (cons false (cons false (cons true (cons false (R))))), .B⟩ = some ⟨cons true (cons true (cons true (cons true (L)))), cons true (cons false (R)), .B⟩ := by
  have hn : 7 = 7 := by omega
  have h0 : steps 7 ⟨cons false (L), cons true (cons false (cons false (cons true (cons false (R))))), .B⟩ = some ⟨cons true (cons true (cons true (cons true (L)))), cons true (cons false (R)), .B⟩ := rfl
  exact steps_congr trans hn (h0)

theorem ie_c (L R : Tape) :
    steps (8) ⟨cons false (L), cons false (cons false (cons true (cons false (R)))), .B⟩ = some ⟨cons false (cons true (cons true (cons false (cons true (L))))), R, .B⟩ := by
  have hn : 8 = 8 := by omega
  have h0 : steps 8 ⟨cons false (L), cons false (cons false (cons true (cons false (R)))), .B⟩ = some ⟨cons false (cons true (cons true (cons false (cons true (L))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

end H65352
