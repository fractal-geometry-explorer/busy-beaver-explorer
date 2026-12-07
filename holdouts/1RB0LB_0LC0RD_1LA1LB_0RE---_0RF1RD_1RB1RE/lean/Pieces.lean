import Machine

/-! # 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE: the pieces of a sweep

Proved for every count and every tape around them by `tools/py/bbtools/symtm.py` (the folder's `py/pieces.py` rewrites this file); `SweepAll.lean` puts them together. -/

namespace H37222

open TM

/-- The last counter, at the right end: F turns and C starts left. -/
theorem p_start (n : Nat) (L : Tape) :
    steps (2 * n + 6) ⟨cons false (rep (n + 1) [true, false] (cons false (L))), blank, .F⟩ = some ⟨L, cons false (cons false (cons true (rep (n + 1) [false, true] (cons false (blank))))), .C⟩ := by
  have hn : 2 + (0 + ((n + 1) * 2 + (2))) = 2 * n + 6 := by omega
  have h0 : steps 2 ⟨cons false (rep (n + 1) [true, false] (cons false (L))), blank, .F⟩ = some ⟨cons false (rep (n + 1) [true, false] (cons false (L))), cons true (cons false (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (n + 1) [true, false] (cons false (L))), cons true (cons false (blank)), .C⟩ = some ⟨rep (n + 1) [false, true] (cons false (cons false (L))), cons true (cons false (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (n + 1) [true, false] (cons false (L))) = rep (n + 1) [false, true] (cons false (cons false (L))) from
      rep_rotate (n + 1) [false] [true, false] [false, true] rfl (cons false (L))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((n + 1) * 2) ⟨rep (n + 1) [false, true] (cons false (cons false (L))), cons true (cons false (blank)), .C⟩ = some ⟨cons false (cons false (L)), cons true (rep (n + 1) [false, true] (cons false (blank))), .C⟩ :=
    cross_l trans c2 (n + 1) (cons false (cons false (L))) (cons false (blank))
  have h3 : steps 2 ⟨cons false (cons false (L)), cons true (rep (n + 1) [false, true] (cons false (blank))), .C⟩ = some ⟨L, cons false (cons false (cons true (rep (n + 1) [false, true] (cons false (blank))))), .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- C crosses one counter and its left separator going left. -/
theorem p_left (n : Nat) (L R : Tape) :
    steps (2 * n + 3) ⟨rep (n + 1) [true, false] (cons false (L)), cons false (R), .C⟩ = some ⟨L, cons false (cons false (rep (n) [true, false] (cons false (cons true (R))))), .C⟩ := by
  have hn : 2 + ((n) * 2 + (1)) = 2 * n + 3 := by omega
  have h0 : steps 2 ⟨rep (n + 1) [true, false] (cons false (L)), cons false (R), .C⟩ = some ⟨rep (n) [true, false] (cons false (L)), cons false (cons false (cons true (R))), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .B⟩ = some ⟨L, app [false] (app [true, false] R), .B⟩ := fun _ _ => rfl
  have h1 : steps ((n) * 2) ⟨rep (n) [true, false] (cons false (L)), cons false (cons false (cons true (R))), .B⟩ = some ⟨cons false (L), cons false (rep (n) [true, false] (cons false (cons true (R)))), .B⟩ :=
    cross_l trans c1 (n) (cons false (L)) (cons false (cons true (R)))
  have h2 : steps 1 ⟨cons false (L), cons false (rep (n) [true, false] (cons false (cons true (R)))), .B⟩ = some ⟨L, cons false (cons false (rep (n) [true, false] (cons false (cons true (R))))), .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- At the marker 10: a loses one, the marker turns to 00, and F crosses the first counter going right. -/
theorem p_mark10 (a n : Nat) (L R : Tape) :
    steps (2 * n + 7) ⟨cons true (rep (a + 1) [true, false] (L)), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons false (cons true (rep (n) [false, true] (cons false (cons false (cons false (rep (a) [true, false] (L)))))))), cons true (R), .F⟩ := by
  have hn : 4 + (0 + ((n) * 2 + (3))) = 2 * n + 7 := by omega
  have h0 : steps 4 ⟨cons true (rep (a + 1) [true, false] (L)), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons false (cons false (rep (a) [true, false] (L)))), cons true (rep (n) [false, true] (cons false (cons false (cons true (R))))), .E⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons false (cons false (rep (a) [true, false] (L)))), cons true (rep (n) [false, true] (cons false (cons false (cons true (R))))), .E⟩ = some ⟨cons false (cons false (cons false (rep (a) [true, false] (L)))), rep (n) [true, false] (cons true (cons false (cons false (cons true (R))))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (n) [false, true] (cons false (cons false (cons true (R))))) = rep (n) [true, false] (cons true (cons false (cons false (cons true (R))))) from
      rep_rotate (n) [true] [false, true] [true, false] rfl (cons false (cons false (cons true (R))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [false, true] L), R, .E⟩ := fun _ _ => rfl
  have h2 : steps ((n) * 2) ⟨cons false (cons false (cons false (rep (a) [true, false] (L)))), rep (n) [true, false] (cons true (cons false (cons false (cons true (R))))), .E⟩ = some ⟨rep (n) [false, true] (cons false (cons false (cons false (rep (a) [true, false] (L))))), cons true (cons false (cons false (cons true (R)))), .E⟩ :=
    cross_r trans c2 (n) (cons false (cons false (cons false (rep (a) [true, false] (L))))) (cons true (cons false (cons false (cons true (R)))))
  have h3 : steps 3 ⟨rep (n) [false, true] (cons false (cons false (cons false (rep (a) [true, false] (L))))), cons true (cons false (cons false (cons true (R)))), .E⟩ = some ⟨cons false (cons false (cons true (rep (n) [false, true] (cons false (cons false (cons false (rep (a) [true, false] (L)))))))), cons true (R), .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- At the marker 00: the marker turns to 10, and F crosses the first counter going right. -/
theorem p_mark00 (a n : Nat) (L R : Tape) :
    steps (2 * n + 5) ⟨cons false (rep (a + 1) [true, false] (L)), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons false (rep (n) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L)))))), cons true (R), .F⟩ := by
  have hn : 3 + ((n) * 2 + (2)) = 2 * n + 5 := by omega
  have h0 : steps 3 ⟨cons false (rep (a + 1) [true, false] (L)), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons true (rep (a + 1) [true, false] (L))), rep (n) [false, true] (cons false (cons false (cons true (R)))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h1 : steps ((n) * 2) ⟨cons false (cons true (rep (a + 1) [true, false] (L))), rep (n) [false, true] (cons false (cons false (cons true (R)))), .D⟩ = some ⟨rep (n) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L)))), cons false (cons false (cons true (R))), .D⟩ :=
    cross_r trans c1 (n) (cons false (cons true (rep (a + 1) [true, false] (L)))) (cons false (cons false (cons true (R))))
  have h2 : steps 2 ⟨rep (n) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L)))), cons false (cons false (cons true (R))), .D⟩ = some ⟨cons false (cons false (rep (n) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L)))))), cons true (R), .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- F crosses two counters going right. -/
theorem p_pair (m n : Nat) (L R : Tape) :
    steps (2 * m + 2 * n + 6) ⟨L, cons true (rep (n) [false, true] (cons false (cons false (cons true (rep (m) [false, true] (cons false (cons false (cons true (R))))))))), .F⟩ = some ⟨cons false (cons false (rep (m) [true, false] (cons false (cons true (cons false (cons true (rep (n) [false, true] (L)))))))), cons true (R), .F⟩ := by
  have hn : 0 + ((n) * 2 + (4 + ((m) * 2 + (2)))) = 2 * m + 2 * n + 6 := by omega
  have h0 : steps 0 ⟨L, cons true (rep (n) [false, true] (cons false (cons false (cons true (rep (m) [false, true] (cons false (cons false (cons true (R))))))))), .F⟩ = some ⟨L, rep (n) [true, false] (cons true (cons false (cons false (cons true (rep (m) [false, true] (cons false (cons false (cons true (R))))))))), .F⟩ := by
    simp only [steps_zero, show cons true (rep (n) [false, true] (cons false (cons false (cons true (rep (m) [false, true] (cons false (cons false (cons true (R))))))))) = rep (n) [true, false] (cons true (cons false (cons false (cons true (rep (m) [false, true] (cons false (cons false (cons true (R))))))))) from
      rep_rotate (n) [true] [false, true] [true, false] rfl (cons false (cons false (cons true (rep (m) [false, true] (cons false (cons false (cons true (R))))))))]
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .F⟩ = some ⟨app [] (app [false, true] L), R, .F⟩ := fun _ _ => rfl
  have h1 : steps ((n) * 2) ⟨L, rep (n) [true, false] (cons true (cons false (cons false (cons true (rep (m) [false, true] (cons false (cons false (cons true (R))))))))), .F⟩ = some ⟨rep (n) [false, true] (L), cons true (cons false (cons false (cons true (rep (m) [false, true] (cons false (cons false (cons true (R)))))))), .F⟩ :=
    cross_r trans c1 (n) (L) (cons true (cons false (cons false (cons true (rep (m) [false, true] (cons false (cons false (cons true (R)))))))))
  have h2 : steps 4 ⟨rep (n) [false, true] (L), cons true (cons false (cons false (cons true (rep (m) [false, true] (cons false (cons false (cons true (R)))))))), .F⟩ = some ⟨cons false (cons true (cons false (cons true (rep (n) [false, true] (L))))), rep (m) [false, true] (cons false (cons false (cons true (R)))), .D⟩ := rfl
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h3 : steps ((m) * 2) ⟨cons false (cons true (cons false (cons true (rep (n) [false, true] (L))))), rep (m) [false, true] (cons false (cons false (cons true (R)))), .D⟩ = some ⟨rep (m) [true, false] (cons false (cons true (cons false (cons true (rep (n) [false, true] (L)))))), cons false (cons false (cons true (R))), .D⟩ :=
    cross_r trans c3 (m) (cons false (cons true (cons false (cons true (rep (n) [false, true] (L)))))) (cons false (cons false (cons true (R))))
  have h4 : steps 2 ⟨rep (m) [true, false] (cons false (cons true (cons false (cons true (rep (n) [false, true] (L)))))), cons false (cons false (cons true (R))), .D⟩ = some ⟨cons false (cons false (rep (m) [true, false] (cons false (cons true (cons false (cons true (rep (n) [false, true] (L)))))))), cons true (R), .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- F crosses the last counter and is back at the right end. -/
theorem p_finish (n : Nat) (L : Tape) :
    steps (2 * n + 6) ⟨L, cons true (rep (n + 1) [false, true] (cons false (cons true (blank)))), .F⟩ = some ⟨cons false (cons true (cons false (cons true (rep (n + 1) [false, true] (L))))), blank, .F⟩ := by
  have hn : 0 + ((n + 1) * 2 + (4)) = 2 * n + 6 := by omega
  have h0 : steps 0 ⟨L, cons true (rep (n + 1) [false, true] (cons false (cons true (blank)))), .F⟩ = some ⟨L, rep (n + 1) [true, false] (cons true (cons false (cons true (blank)))), .F⟩ := by
    simp only [steps_zero, show cons true (rep (n + 1) [false, true] (cons false (cons true (blank)))) = rep (n + 1) [true, false] (cons true (cons false (cons true (blank)))) from
      rep_rotate (n + 1) [true] [false, true] [true, false] rfl (cons false (cons true (blank)))]
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .F⟩ = some ⟨app [] (app [false, true] L), R, .F⟩ := fun _ _ => rfl
  have h1 : steps ((n + 1) * 2) ⟨L, rep (n + 1) [true, false] (cons true (cons false (cons true (blank)))), .F⟩ = some ⟨rep (n + 1) [false, true] (L), cons true (cons false (cons true (blank))), .F⟩ :=
    cross_r trans c1 (n + 1) (L) (cons true (cons false (cons true (blank))))
  have h2 : steps 4 ⟨rep (n + 1) [false, true] (L), cons true (cons false (cons true (blank))), .F⟩ = some ⟨cons false (cons true (cons false (cons true (rep (n + 1) [false, true] (L))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

end H37222
