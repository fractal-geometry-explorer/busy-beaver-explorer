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

/-- With an odd number of counters: F crosses the last two and is back at the right end, one cell further right. -/
theorem p_finish_odd (c e : Nat) (L : Tape) :
    steps (2 * c + 2 * e + 10) ⟨L, cons true (rep (c) [false, true] (cons false (cons false (cons true (rep (e + 2) [false, true] (blank)))))), .F⟩ = some ⟨cons false (cons false (rep (e + 2) [true, false] (cons false (cons true (cons false (cons true (rep (c) [false, true] (L)))))))), blank, .F⟩ := by
  have hn : 0 + ((c) * 2 + (4 + ((e + 2) * 2 + (2)))) = 2 * c + 2 * e + 10 := by omega
  have h0 : steps 0 ⟨L, cons true (rep (c) [false, true] (cons false (cons false (cons true (rep (e + 2) [false, true] (blank)))))), .F⟩ = some ⟨L, rep (c) [true, false] (cons true (cons false (cons false (cons true (rep (e + 2) [false, true] (blank)))))), .F⟩ := by
    simp only [steps_zero, show cons true (rep (c) [false, true] (cons false (cons false (cons true (rep (e + 2) [false, true] (blank)))))) = rep (c) [true, false] (cons true (cons false (cons false (cons true (rep (e + 2) [false, true] (blank)))))) from
      rep_rotate (c) [true] [false, true] [true, false] rfl (cons false (cons false (cons true (rep (e + 2) [false, true] (blank)))))]
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .F⟩ = some ⟨app [] (app [false, true] L), R, .F⟩ := fun _ _ => rfl
  have h1 : steps ((c) * 2) ⟨L, rep (c) [true, false] (cons true (cons false (cons false (cons true (rep (e + 2) [false, true] (blank)))))), .F⟩ = some ⟨rep (c) [false, true] (L), cons true (cons false (cons false (cons true (rep (e + 2) [false, true] (blank))))), .F⟩ :=
    cross_r trans c1 (c) (L) (cons true (cons false (cons false (cons true (rep (e + 2) [false, true] (blank))))))
  have h2 : steps 4 ⟨rep (c) [false, true] (L), cons true (cons false (cons false (cons true (rep (e + 2) [false, true] (blank))))), .F⟩ = some ⟨cons false (cons true (cons false (cons true (rep (c) [false, true] (L))))), rep (e + 2) [false, true] (blank), .D⟩ := rfl
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h3 : steps ((e + 2) * 2) ⟨cons false (cons true (cons false (cons true (rep (c) [false, true] (L))))), rep (e + 2) [false, true] (blank), .D⟩ = some ⟨rep (e + 2) [true, false] (cons false (cons true (cons false (cons true (rep (c) [false, true] (L)))))), blank, .D⟩ :=
    cross_r trans c3 (e + 2) (cons false (cons true (cons false (cons true (rep (c) [false, true] (L)))))) (blank)
  have h4 : steps 2 ⟨rep (e + 2) [true, false] (cons false (cons true (cons false (cons true (rep (c) [false, true] (L)))))), blank, .D⟩ = some ⟨cons false (cons false (rep (e + 2) [true, false] (cons false (cons true (cons false (cons true (rep (c) [false, true] (L)))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- The next sweep after an odd one: the empty cell pair at the right end is a new counter 0, and C starts left. -/
theorem p_start0 (n : Nat) (L : Tape) :
    steps (2 * n + 7) ⟨cons false (cons false (rep (n + 1) [true, false] (cons false (L)))), blank, .F⟩ = some ⟨L, cons false (cons false (rep (n) [true, false] (cons false (cons true (cons false (cons true (cons false (blank)))))))), .C⟩ := by
  have hn : 6 + ((n) * 2 + (1)) = 2 * n + 7 := by omega
  have h0 : steps 6 ⟨cons false (cons false (rep (n + 1) [true, false] (cons false (L)))), blank, .F⟩ = some ⟨rep (n) [true, false] (cons false (L)), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .B⟩ = some ⟨L, app [false] (app [true, false] R), .B⟩ := fun _ _ => rfl
  have h1 : steps ((n) * 2) ⟨rep (n) [true, false] (cons false (L)), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ = some ⟨cons false (L), cons false (rep (n) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ :=
    cross_l trans c1 (n) (cons false (L)) (cons false (cons true (cons false (cons true (cons false (blank))))))
  have h2 : steps 1 ⟨cons false (L), cons false (rep (n) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ = some ⟨L, cons false (cons false (rep (n) [true, false] (cons false (cons true (cons false (cons true (cons false (blank)))))))), .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- F crosses an empty last counter, which becomes 2. -/
theorem p_finish0 (L : Tape) :
    steps (4) ⟨L, cons true (cons false (cons true (blank))), .F⟩ = some ⟨cons false (cons true (cons false (cons true (L)))), blank, .F⟩ := by
  have hn : 4 = 4 := by omega
  have h0 : steps 4 ⟨L, cons true (cons false (cons true (blank))), .F⟩ = some ⟨cons false (cons true (cons false (cons true (L)))), blank, .F⟩ := rfl
  exact steps_congr trans hn (h0)

/-- At the gap 000 (left by an event): the counter left of it gains one and the gap closes to a separator. -/
theorem p_mark000 (n x : Nat) (L R : Tape) :
    steps (2 * n + 5) ⟨cons false (cons false (rep (x + 1) [true, false] (L))), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons false (rep (n) [true, false] (cons false (cons true (cons false (rep (x + 1) [true, false] (L))))))), cons true (R), .F⟩ := by
  have hn : 3 + ((n) * 2 + (2)) = 2 * n + 5 := by omega
  have h0 : steps 3 ⟨cons false (cons false (rep (x + 1) [true, false] (L))), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons true (cons false (rep (x + 1) [true, false] (L)))), rep (n) [false, true] (cons false (cons false (cons true (R)))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h1 : steps ((n) * 2) ⟨cons false (cons true (cons false (rep (x + 1) [true, false] (L)))), rep (n) [false, true] (cons false (cons false (cons true (R)))), .D⟩ = some ⟨rep (n) [true, false] (cons false (cons true (cons false (rep (x + 1) [true, false] (L))))), cons false (cons false (cons true (R))), .D⟩ :=
    cross_r trans c1 (n) (cons false (cons true (cons false (rep (x + 1) [true, false] (L))))) (cons false (cons false (cons true (R))))
  have h2 : steps 2 ⟨rep (n) [true, false] (cons false (cons true (cons false (rep (x + 1) [true, false] (L))))), cons false (cons false (cons true (R))), .D⟩ = some ⟨cons false (cons false (rep (n) [true, false] (cons false (cons true (cons false (rep (x + 1) [true, false] (L))))))), cons true (R), .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- At the gap 100: it becomes 110. -/
theorem p_mark100 (n x : Nat) (L R : Tape) :
    steps (2 * n + 5) ⟨cons false (cons true (rep (x + 1) [true, false] (L))), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons false (rep (n) [true, false] (cons false (cons true (cons true (rep (x + 1) [true, false] (L))))))), cons true (R), .F⟩ := by
  have hn : 3 + ((n) * 2 + (2)) = 2 * n + 5 := by omega
  have h0 : steps 3 ⟨cons false (cons true (rep (x + 1) [true, false] (L))), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons true (cons true (rep (x + 1) [true, false] (L)))), rep (n) [false, true] (cons false (cons false (cons true (R)))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h1 : steps ((n) * 2) ⟨cons false (cons true (cons true (rep (x + 1) [true, false] (L)))), rep (n) [false, true] (cons false (cons false (cons true (R)))), .D⟩ = some ⟨rep (n) [true, false] (cons false (cons true (cons true (rep (x + 1) [true, false] (L))))), cons false (cons false (cons true (R))), .D⟩ :=
    cross_r trans c1 (n) (cons false (cons true (cons true (rep (x + 1) [true, false] (L))))) (cons false (cons false (cons true (R))))
  have h2 : steps 2 ⟨rep (n) [true, false] (cons false (cons true (cons true (rep (x + 1) [true, false] (L))))), cons false (cons false (cons true (R))), .D⟩ = some ⟨cons false (cons false (rep (n) [true, false] (cons false (cons true (cons true (rep (x + 1) [true, false] (L))))))), cons true (R), .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- At the gap 110: it becomes 000 and the first counter gains one. -/
theorem p_mark110 (n x : Nat) (L R : Tape) :
    steps (2 * n + 7) ⟨cons true (cons true (rep (x + 1) [true, false] (L))), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons false (cons true (rep (n) [false, true] (cons false (cons false (rep (x + 1) [true, false] (L))))))), cons true (R), .F⟩ := by
  have hn : 4 + (0 + ((n) * 2 + (3))) = 2 * n + 7 := by omega
  have h0 : steps 4 ⟨cons true (cons true (rep (x + 1) [true, false] (L))), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons false (rep (x + 1) [true, false] (L))), cons true (rep (n) [false, true] (cons false (cons false (cons true (R))))), .E⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons false (rep (x + 1) [true, false] (L))), cons true (rep (n) [false, true] (cons false (cons false (cons true (R))))), .E⟩ = some ⟨cons false (cons false (rep (x + 1) [true, false] (L))), rep (n) [true, false] (cons true (cons false (cons false (cons true (R))))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (n) [false, true] (cons false (cons false (cons true (R))))) = rep (n) [true, false] (cons true (cons false (cons false (cons true (R))))) from
      rep_rotate (n) [true] [false, true] [true, false] rfl (cons false (cons false (cons true (R))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [false, true] L), R, .E⟩ := fun _ _ => rfl
  have h2 : steps ((n) * 2) ⟨cons false (cons false (rep (x + 1) [true, false] (L))), rep (n) [true, false] (cons true (cons false (cons false (cons true (R))))), .E⟩ = some ⟨rep (n) [false, true] (cons false (cons false (rep (x + 1) [true, false] (L)))), cons true (cons false (cons false (cons true (R)))), .E⟩ :=
    cross_r trans c2 (n) (cons false (cons false (rep (x + 1) [true, false] (L)))) (cons true (cons false (cons false (cons true (R)))))
  have h3 : steps 3 ⟨rep (n) [false, true] (cons false (cons false (rep (x + 1) [true, false] (L)))), cons true (cons false (cons false (cons true (R)))), .E⟩ = some ⟨cons false (cons false (cons true (rep (n) [false, true] (cons false (cons false (rep (x + 1) [true, false] (L))))))), cons true (R), .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- No marker left: C turns at the blank tape. -/
theorem p_wall (n : Nat) (R : Tape) :
    steps (2 * n + 5) ⟨blank, cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons false (rep (n) [true, false] (cons false (cons true (blank))))), cons true (R), .F⟩ := by
  have hn : 3 + ((n) * 2 + (2)) = 2 * n + 5 := by omega
  have h0 : steps 3 ⟨blank, cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons true (blank)), rep (n) [false, true] (cons false (cons false (cons true (R)))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h1 : steps ((n) * 2) ⟨cons false (cons true (blank)), rep (n) [false, true] (cons false (cons false (cons true (R)))), .D⟩ = some ⟨rep (n) [true, false] (cons false (cons true (blank))), cons false (cons false (cons true (R))), .D⟩ :=
    cross_r trans c1 (n) (cons false (cons true (blank))) (cons false (cons false (cons true (R))))
  have h2 : steps 2 ⟨rep (n) [true, false] (cons false (cons true (blank))), cons false (cons false (cons true (R))), .D⟩ = some ⟨cons false (cons false (rep (n) [true, false] (cons false (cons true (blank))))), cons true (R), .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The turn at any gap ending in 00 (the cell left of the separator is 0), whatever lies beyond. -/
theorem p_turn0 (n : Nat) (L R : Tape) :
    steps (2 * n + 5) ⟨cons false (L), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons false (rep (n) [true, false] (cons false (cons true (L))))), cons true (R), .F⟩ := by
  have hn : 3 + ((n) * 2 + (2)) = 2 * n + 5 := by omega
  have h0 : steps 3 ⟨cons false (L), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons true (L)), rep (n) [false, true] (cons false (cons false (cons true (R)))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h1 : steps ((n) * 2) ⟨cons false (cons true (L)), rep (n) [false, true] (cons false (cons false (cons true (R)))), .D⟩ = some ⟨rep (n) [true, false] (cons false (cons true (L))), cons false (cons false (cons true (R))), .D⟩ :=
    cross_r trans c1 (n) (cons false (cons true (L))) (cons false (cons false (cons true (R))))
  have h2 : steps 2 ⟨rep (n) [true, false] (cons false (cons true (L))), cons false (cons false (cons true (R))), .D⟩ = some ⟨cons false (cons false (rep (n) [true, false] (cons false (cons true (L))))), cons true (R), .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The turn at any gap ending in 110, and at the gap 10 behind a counter (whose last cell is the other 1). -/
theorem p_turn11 (n : Nat) (L R : Tape) :
    steps (2 * n + 7) ⟨cons true (cons true (L)), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons false (cons true (rep (n) [false, true] (cons false (cons false (L)))))), cons true (R), .F⟩ := by
  have hn : 4 + (0 + ((n) * 2 + (3))) = 2 * n + 7 := by omega
  have h0 : steps 4 ⟨cons true (cons true (L)), cons false (rep (n) [false, true] (cons false (cons false (cons true (R))))), .C⟩ = some ⟨cons false (cons false (L)), cons true (rep (n) [false, true] (cons false (cons false (cons true (R))))), .E⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons false (L)), cons true (rep (n) [false, true] (cons false (cons false (cons true (R))))), .E⟩ = some ⟨cons false (cons false (L)), rep (n) [true, false] (cons true (cons false (cons false (cons true (R))))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (n) [false, true] (cons false (cons false (cons true (R))))) = rep (n) [true, false] (cons true (cons false (cons false (cons true (R))))) from
      rep_rotate (n) [true] [false, true] [true, false] rfl (cons false (cons false (cons true (R))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [false, true] L), R, .E⟩ := fun _ _ => rfl
  have h2 : steps ((n) * 2) ⟨cons false (cons false (L)), rep (n) [true, false] (cons true (cons false (cons false (cons true (R))))), .E⟩ = some ⟨rep (n) [false, true] (cons false (cons false (L))), cons true (cons false (cons false (cons true (R)))), .E⟩ :=
    cross_r trans c2 (n) (cons false (cons false (L))) (cons true (cons false (cons false (cons true (R)))))
  have h3 : steps 3 ⟨rep (n) [false, true] (cons false (cons false (L))), cons true (cons false (cons false (cons true (R)))), .E⟩ = some ⟨cons false (cons false (cons true (rep (n) [false, true] (cons false (cons false (L)))))), cons true (R), .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- After an odd sweep with an even number of counters: F crosses the last counter and the empty one. -/
theorem p_finish_odd0 (c : Nat) (L : Tape) :
    steps (2 * c + 8) ⟨L, cons true (rep (c) [false, true] (cons false (cons false (cons true (cons false (cons true (blank))))))), .F⟩ = some ⟨cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (c) [false, true] (L))))))))), blank, .F⟩ := by
  have hn : 0 + ((c) * 2 + (8)) = 2 * c + 8 := by omega
  have h0 : steps 0 ⟨L, cons true (rep (c) [false, true] (cons false (cons false (cons true (cons false (cons true (blank))))))), .F⟩ = some ⟨L, rep (c) [true, false] (cons true (cons false (cons false (cons true (cons false (cons true (blank))))))), .F⟩ := by
    simp only [steps_zero, show cons true (rep (c) [false, true] (cons false (cons false (cons true (cons false (cons true (blank))))))) = rep (c) [true, false] (cons true (cons false (cons false (cons true (cons false (cons true (blank))))))) from
      rep_rotate (c) [true] [false, true] [true, false] rfl (cons false (cons false (cons true (cons false (cons true (blank))))))]
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .F⟩ = some ⟨app [] (app [false, true] L), R, .F⟩ := fun _ _ => rfl
  have h1 : steps ((c) * 2) ⟨L, rep (c) [true, false] (cons true (cons false (cons false (cons true (cons false (cons true (blank))))))), .F⟩ = some ⟨rep (c) [false, true] (L), cons true (cons false (cons false (cons true (cons false (cons true (blank)))))), .F⟩ :=
    cross_r trans c1 (c) (L) (cons true (cons false (cons false (cons true (cons false (cons true (blank)))))))
  have h2 : steps 8 ⟨rep (c) [false, true] (L), cons true (cons false (cons false (cons true (cons false (cons true (blank)))))), .F⟩ = some ⟨cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (c) [false, true] (L))))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- A whole sweep with one counter behind the gap 10. -/
theorem single_10_end (a e : Nat) (L : Tape) :
    steps (4 * e + 17) ⟨cons false (rep (e + 1) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L))))), blank, .F⟩ = some ⟨cons false (cons false (cons true (rep (e + 1) [false, true] (cons false (cons true (cons false (cons false (cons false (rep (a) [true, false] (L)))))))))), blank, .F⟩ := by
  have hn : 2 + (0 + ((e + 1) * 2 + (8 + (0 + ((e + 1) * 2 + (3)))))) = 4 * e + 17 := by omega
  have h0 : steps 2 ⟨cons false (rep (e + 1) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L))))), blank, .F⟩ = some ⟨cons false (rep (e + 1) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L))))), cons true (cons false (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (e + 1) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L))))), cons true (cons false (blank)), .C⟩ = some ⟨rep (e + 1) [false, true] (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))), cons true (cons false (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (e + 1) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L))))) = rep (e + 1) [false, true] (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))) from
      rep_rotate (e + 1) [false] [true, false] [false, true] rfl (cons false (cons true (rep (a + 1) [true, false] (L))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((e + 1) * 2) ⟨rep (e + 1) [false, true] (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))), cons true (cons false (blank)), .C⟩ = some ⟨cons false (cons false (cons true (rep (a + 1) [true, false] (L)))), cons true (rep (e + 1) [false, true] (cons false (blank))), .C⟩ :=
    cross_l trans c2 (e + 1) (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))) (cons false (blank))
  have h3 : steps 8 ⟨cons false (cons false (cons true (rep (a + 1) [true, false] (L)))), cons true (rep (e + 1) [false, true] (cons false (blank))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (cons false (rep (a) [true, false] (L)))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .E⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons true (cons false (cons false (cons false (rep (a) [true, false] (L)))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .E⟩ = some ⟨cons false (cons true (cons false (cons false (cons false (rep (a) [true, false] (L)))))), rep (e + 1) [true, false] (cons true (cons false (blank))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (e + 1) [false, true] (cons false (blank))) = rep (e + 1) [true, false] (cons true (cons false (blank))) from
      rep_rotate (e + 1) [true] [false, true] [true, false] rfl (cons false (blank))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [false, true] L), R, .E⟩ := fun _ _ => rfl
  have h5 : steps ((e + 1) * 2) ⟨cons false (cons true (cons false (cons false (cons false (rep (a) [true, false] (L)))))), rep (e + 1) [true, false] (cons true (cons false (blank))), .E⟩ = some ⟨rep (e + 1) [false, true] (cons false (cons true (cons false (cons false (cons false (rep (a) [true, false] (L))))))), cons true (cons false (blank)), .E⟩ :=
    cross_r trans c5 (e + 1) (cons false (cons true (cons false (cons false (cons false (rep (a) [true, false] (L))))))) (cons true (cons false (blank)))
  have h6 : steps 3 ⟨rep (e + 1) [false, true] (cons false (cons true (cons false (cons false (cons false (rep (a) [true, false] (L))))))), cons true (cons false (blank)), .E⟩ = some ⟨cons false (cons false (cons true (rep (e + 1) [false, true] (cons false (cons true (cons false (cons false (cons false (rep (a) [true, false] (L)))))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- A whole sweep with one counter behind the gap 10, after an odd sweep. -/
theorem single_10_after_odd (a e : Nat) (L : Tape) :
    steps (4 * e + 18) ⟨cons false (cons false (rep (e + 1) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L)))))), blank, .F⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons false (rep (e) [true, false] (cons true (cons false (cons false (cons false (rep (a) [true, false] (L)))))))))))), blank, .F⟩ := by
  have hn : 6 + ((e) * 2 + (6 + (0 + ((e) * 2 + (6))))) = 4 * e + 18 := by omega
  have h0 : steps 6 ⟨cons false (cons false (rep (e + 1) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L)))))), blank, .F⟩ = some ⟨rep (e) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L)))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .B⟩ = some ⟨L, app [false] (app [true, false] R), .B⟩ := fun _ _ => rfl
  have h1 : steps ((e) * 2) ⟨rep (e) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L)))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ = some ⟨cons false (cons true (rep (a + 1) [true, false] (L))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ :=
    cross_l trans c1 (e) (cons false (cons true (rep (a + 1) [true, false] (L)))) (cons false (cons true (cons false (cons true (cons false (blank))))))
  have h2 : steps 6 ⟨cons false (cons true (rep (a + 1) [true, false] (L))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ = some ⟨cons true (cons false (cons false (cons false (rep (a) [true, false] (L))))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ := rfl
  have h3 : steps 0 ⟨cons true (cons false (cons false (cons false (rep (a) [true, false] (L))))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ = some ⟨cons true (cons false (cons false (cons false (rep (a) [true, false] (L))))), rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))) = rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))) from
      rep_rotate (e) [false] [true, false] [false, true] rfl (cons false (cons true (cons false (cons true (cons false (blank))))))]
  have c4 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h4 : steps ((e) * 2) ⟨cons true (cons false (cons false (cons false (rep (a) [true, false] (L))))), rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ = some ⟨rep (e) [true, false] (cons true (cons false (cons false (cons false (rep (a) [true, false] (L)))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .D⟩ :=
    cross_r trans c4 (e) (cons true (cons false (cons false (cons false (rep (a) [true, false] (L)))))) (cons false (cons false (cons true (cons false (cons true (cons false (blank)))))))
  have h5 : steps 6 ⟨rep (e) [true, false] (cons true (cons false (cons false (cons false (rep (a) [true, false] (L)))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .D⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons false (rep (e) [true, false] (cons true (cons false (cons false (cons false (rep (a) [true, false] (L)))))))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

/-- A whole sweep with one counter behind the gap 00. -/
theorem single_00_end (a e : Nat) (L : Tape) :
    steps (4 * e + 15) ⟨cons false (rep (e + 1) [true, false] (cons false (cons false (rep (a + 1) [true, false] (L))))), blank, .F⟩ = some ⟨cons false (cons false (cons true (rep (e + 1) [false, true] (cons false (cons false (cons true (rep (a + 1) [true, false] (L)))))))), blank, .F⟩ := by
  have hn : 2 + (0 + ((e + 1) * 2 + (6 + (0 + ((e + 1) * 2 + (3)))))) = 4 * e + 15 := by omega
  have h0 : steps 2 ⟨cons false (rep (e + 1) [true, false] (cons false (cons false (rep (a + 1) [true, false] (L))))), blank, .F⟩ = some ⟨cons false (rep (e + 1) [true, false] (cons false (cons false (rep (a + 1) [true, false] (L))))), cons true (cons false (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (e + 1) [true, false] (cons false (cons false (rep (a + 1) [true, false] (L))))), cons true (cons false (blank)), .C⟩ = some ⟨rep (e + 1) [false, true] (cons false (cons false (cons false (rep (a + 1) [true, false] (L))))), cons true (cons false (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (e + 1) [true, false] (cons false (cons false (rep (a + 1) [true, false] (L))))) = rep (e + 1) [false, true] (cons false (cons false (cons false (rep (a + 1) [true, false] (L))))) from
      rep_rotate (e + 1) [false] [true, false] [false, true] rfl (cons false (cons false (rep (a + 1) [true, false] (L))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((e + 1) * 2) ⟨rep (e + 1) [false, true] (cons false (cons false (cons false (rep (a + 1) [true, false] (L))))), cons true (cons false (blank)), .C⟩ = some ⟨cons false (cons false (cons false (rep (a + 1) [true, false] (L)))), cons true (rep (e + 1) [false, true] (cons false (blank))), .C⟩ :=
    cross_l trans c2 (e + 1) (cons false (cons false (cons false (rep (a + 1) [true, false] (L))))) (cons false (blank))
  have h3 : steps 6 ⟨cons false (cons false (cons false (rep (a + 1) [true, false] (L)))), cons true (rep (e + 1) [false, true] (cons false (blank))), .C⟩ = some ⟨cons false (cons false (cons true (rep (a + 1) [true, false] (L)))), cons true (rep (e + 1) [false, true] (cons false (blank))), .E⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons false (cons true (rep (a + 1) [true, false] (L)))), cons true (rep (e + 1) [false, true] (cons false (blank))), .E⟩ = some ⟨cons false (cons false (cons true (rep (a + 1) [true, false] (L)))), rep (e + 1) [true, false] (cons true (cons false (blank))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (e + 1) [false, true] (cons false (blank))) = rep (e + 1) [true, false] (cons true (cons false (blank))) from
      rep_rotate (e + 1) [true] [false, true] [true, false] rfl (cons false (blank))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [false, true] L), R, .E⟩ := fun _ _ => rfl
  have h5 : steps ((e + 1) * 2) ⟨cons false (cons false (cons true (rep (a + 1) [true, false] (L)))), rep (e + 1) [true, false] (cons true (cons false (blank))), .E⟩ = some ⟨rep (e + 1) [false, true] (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))), cons true (cons false (blank)), .E⟩ :=
    cross_r trans c5 (e + 1) (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))) (cons true (cons false (blank)))
  have h6 : steps 3 ⟨rep (e + 1) [false, true] (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))), cons true (cons false (blank)), .E⟩ = some ⟨cons false (cons false (cons true (rep (e + 1) [false, true] (cons false (cons false (cons true (rep (a + 1) [true, false] (L)))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- A whole sweep with one counter behind the gap 00, after an odd sweep. -/
theorem single_00_after_odd (a e : Nat) (L : Tape) :
    steps (4 * e + 16) ⟨cons false (cons false (rep (e + 1) [true, false] (cons false (cons false (rep (a + 1) [true, false] (L)))))), blank, .F⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons false (rep (e) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L)))))))))), blank, .F⟩ := by
  have hn : 6 + ((e) * 2 + (4 + (0 + ((e) * 2 + (6))))) = 4 * e + 16 := by omega
  have h0 : steps 6 ⟨cons false (cons false (rep (e + 1) [true, false] (cons false (cons false (rep (a + 1) [true, false] (L)))))), blank, .F⟩ = some ⟨rep (e) [true, false] (cons false (cons false (rep (a + 1) [true, false] (L)))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .B⟩ = some ⟨L, app [false] (app [true, false] R), .B⟩ := fun _ _ => rfl
  have h1 : steps ((e) * 2) ⟨rep (e) [true, false] (cons false (cons false (rep (a + 1) [true, false] (L)))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ = some ⟨cons false (cons false (rep (a + 1) [true, false] (L))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ :=
    cross_l trans c1 (e) (cons false (cons false (rep (a + 1) [true, false] (L)))) (cons false (cons true (cons false (cons true (cons false (blank))))))
  have h2 : steps 4 ⟨cons false (cons false (rep (a + 1) [true, false] (L))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ = some ⟨cons false (cons true (rep (a + 1) [true, false] (L))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ := rfl
  have h3 : steps 0 ⟨cons false (cons true (rep (a + 1) [true, false] (L))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ = some ⟨cons false (cons true (rep (a + 1) [true, false] (L))), rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))) = rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))) from
      rep_rotate (e) [false] [true, false] [false, true] rfl (cons false (cons true (cons false (cons true (cons false (blank))))))]
  have c4 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h4 : steps ((e) * 2) ⟨cons false (cons true (rep (a + 1) [true, false] (L))), rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ = some ⟨rep (e) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L)))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .D⟩ :=
    cross_r trans c4 (e) (cons false (cons true (rep (a + 1) [true, false] (L)))) (cons false (cons false (cons true (cons false (cons true (cons false (blank)))))))
  have h5 : steps 6 ⟨rep (e) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L)))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .D⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons false (rep (e) [true, false] (cons false (cons true (rep (a + 1) [true, false] (L)))))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

/-- A whole sweep with one counter behind the gap 000. -/
theorem single_000_end (a e : Nat) (L : Tape) :
    steps (4 * e + 15) ⟨cons false (rep (e + 1) [true, false] (cons false (cons false (cons false (rep (a + 1) [true, false] (L)))))), blank, .F⟩ = some ⟨cons false (cons false (cons true (rep (e + 1) [false, true] (cons false (cons false (cons true (cons false (rep (a + 1) [true, false] (L))))))))), blank, .F⟩ := by
  have hn : 2 + (0 + ((e + 1) * 2 + (6 + (0 + ((e + 1) * 2 + (3)))))) = 4 * e + 15 := by omega
  have h0 : steps 2 ⟨cons false (rep (e + 1) [true, false] (cons false (cons false (cons false (rep (a + 1) [true, false] (L)))))), blank, .F⟩ = some ⟨cons false (rep (e + 1) [true, false] (cons false (cons false (cons false (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (e + 1) [true, false] (cons false (cons false (cons false (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .C⟩ = some ⟨rep (e + 1) [false, true] (cons false (cons false (cons false (cons false (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (e + 1) [true, false] (cons false (cons false (cons false (rep (a + 1) [true, false] (L)))))) = rep (e + 1) [false, true] (cons false (cons false (cons false (cons false (rep (a + 1) [true, false] (L)))))) from
      rep_rotate (e + 1) [false] [true, false] [false, true] rfl (cons false (cons false (cons false (rep (a + 1) [true, false] (L)))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((e + 1) * 2) ⟨rep (e + 1) [false, true] (cons false (cons false (cons false (cons false (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .C⟩ = some ⟨cons false (cons false (cons false (cons false (rep (a + 1) [true, false] (L))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .C⟩ :=
    cross_l trans c2 (e + 1) (cons false (cons false (cons false (cons false (rep (a + 1) [true, false] (L)))))) (cons false (blank))
  have h3 : steps 6 ⟨cons false (cons false (cons false (cons false (rep (a + 1) [true, false] (L))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .C⟩ = some ⟨cons false (cons false (cons true (cons false (rep (a + 1) [true, false] (L))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .E⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons false (cons true (cons false (rep (a + 1) [true, false] (L))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .E⟩ = some ⟨cons false (cons false (cons true (cons false (rep (a + 1) [true, false] (L))))), rep (e + 1) [true, false] (cons true (cons false (blank))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (e + 1) [false, true] (cons false (blank))) = rep (e + 1) [true, false] (cons true (cons false (blank))) from
      rep_rotate (e + 1) [true] [false, true] [true, false] rfl (cons false (blank))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [false, true] L), R, .E⟩ := fun _ _ => rfl
  have h5 : steps ((e + 1) * 2) ⟨cons false (cons false (cons true (cons false (rep (a + 1) [true, false] (L))))), rep (e + 1) [true, false] (cons true (cons false (blank))), .E⟩ = some ⟨rep (e + 1) [false, true] (cons false (cons false (cons true (cons false (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .E⟩ :=
    cross_r trans c5 (e + 1) (cons false (cons false (cons true (cons false (rep (a + 1) [true, false] (L)))))) (cons true (cons false (blank)))
  have h6 : steps 3 ⟨rep (e + 1) [false, true] (cons false (cons false (cons true (cons false (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .E⟩ = some ⟨cons false (cons false (cons true (rep (e + 1) [false, true] (cons false (cons false (cons true (cons false (rep (a + 1) [true, false] (L))))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- A whole sweep with one counter behind the gap 000, after an odd sweep. -/
theorem single_000_after_odd (a e : Nat) (L : Tape) :
    steps (4 * e + 16) ⟨cons false (cons false (rep (e + 1) [true, false] (cons false (cons false (cons false (rep (a + 1) [true, false] (L))))))), blank, .F⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons false (rep (e) [true, false] (cons false (cons true (cons false (rep (a + 1) [true, false] (L))))))))))), blank, .F⟩ := by
  have hn : 6 + ((e) * 2 + (4 + (0 + ((e) * 2 + (6))))) = 4 * e + 16 := by omega
  have h0 : steps 6 ⟨cons false (cons false (rep (e + 1) [true, false] (cons false (cons false (cons false (rep (a + 1) [true, false] (L))))))), blank, .F⟩ = some ⟨rep (e) [true, false] (cons false (cons false (cons false (rep (a + 1) [true, false] (L))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .B⟩ = some ⟨L, app [false] (app [true, false] R), .B⟩ := fun _ _ => rfl
  have h1 : steps ((e) * 2) ⟨rep (e) [true, false] (cons false (cons false (cons false (rep (a + 1) [true, false] (L))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ = some ⟨cons false (cons false (cons false (rep (a + 1) [true, false] (L)))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ :=
    cross_l trans c1 (e) (cons false (cons false (cons false (rep (a + 1) [true, false] (L))))) (cons false (cons true (cons false (cons true (cons false (blank))))))
  have h2 : steps 4 ⟨cons false (cons false (cons false (rep (a + 1) [true, false] (L)))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ = some ⟨cons false (cons true (cons false (rep (a + 1) [true, false] (L)))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ := rfl
  have h3 : steps 0 ⟨cons false (cons true (cons false (rep (a + 1) [true, false] (L)))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ = some ⟨cons false (cons true (cons false (rep (a + 1) [true, false] (L)))), rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))) = rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))) from
      rep_rotate (e) [false] [true, false] [false, true] rfl (cons false (cons true (cons false (cons true (cons false (blank))))))]
  have c4 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h4 : steps ((e) * 2) ⟨cons false (cons true (cons false (rep (a + 1) [true, false] (L)))), rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ = some ⟨rep (e) [true, false] (cons false (cons true (cons false (rep (a + 1) [true, false] (L))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .D⟩ :=
    cross_r trans c4 (e) (cons false (cons true (cons false (rep (a + 1) [true, false] (L))))) (cons false (cons false (cons true (cons false (cons true (cons false (blank)))))))
  have h5 : steps 6 ⟨rep (e) [true, false] (cons false (cons true (cons false (rep (a + 1) [true, false] (L))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .D⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons false (rep (e) [true, false] (cons false (cons true (cons false (rep (a + 1) [true, false] (L))))))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

/-- A whole sweep with one counter behind the gap 100. -/
theorem single_100_end (a e : Nat) (L : Tape) :
    steps (4 * e + 15) ⟨cons false (rep (e + 1) [true, false] (cons false (cons false (cons true (rep (a + 1) [true, false] (L)))))), blank, .F⟩ = some ⟨cons false (cons false (cons true (rep (e + 1) [false, true] (cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))))))), blank, .F⟩ := by
  have hn : 2 + (0 + ((e + 1) * 2 + (6 + (0 + ((e + 1) * 2 + (3)))))) = 4 * e + 15 := by omega
  have h0 : steps 2 ⟨cons false (rep (e + 1) [true, false] (cons false (cons false (cons true (rep (a + 1) [true, false] (L)))))), blank, .F⟩ = some ⟨cons false (rep (e + 1) [true, false] (cons false (cons false (cons true (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (e + 1) [true, false] (cons false (cons false (cons true (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .C⟩ = some ⟨rep (e + 1) [false, true] (cons false (cons false (cons false (cons true (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (e + 1) [true, false] (cons false (cons false (cons true (rep (a + 1) [true, false] (L)))))) = rep (e + 1) [false, true] (cons false (cons false (cons false (cons true (rep (a + 1) [true, false] (L)))))) from
      rep_rotate (e + 1) [false] [true, false] [false, true] rfl (cons false (cons false (cons true (rep (a + 1) [true, false] (L)))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((e + 1) * 2) ⟨rep (e + 1) [false, true] (cons false (cons false (cons false (cons true (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .C⟩ = some ⟨cons false (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .C⟩ :=
    cross_l trans c2 (e + 1) (cons false (cons false (cons false (cons true (rep (a + 1) [true, false] (L)))))) (cons false (blank))
  have h3 : steps 6 ⟨cons false (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .C⟩ = some ⟨cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .E⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .E⟩ = some ⟨cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))), rep (e + 1) [true, false] (cons true (cons false (blank))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (e + 1) [false, true] (cons false (blank))) = rep (e + 1) [true, false] (cons true (cons false (blank))) from
      rep_rotate (e + 1) [true] [false, true] [true, false] rfl (cons false (blank))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [false, true] L), R, .E⟩ := fun _ _ => rfl
  have h5 : steps ((e + 1) * 2) ⟨cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))), rep (e + 1) [true, false] (cons true (cons false (blank))), .E⟩ = some ⟨rep (e + 1) [false, true] (cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .E⟩ :=
    cross_r trans c5 (e + 1) (cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))) (cons true (cons false (blank)))
  have h6 : steps 3 ⟨rep (e + 1) [false, true] (cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .E⟩ = some ⟨cons false (cons false (cons true (rep (e + 1) [false, true] (cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- A whole sweep with one counter behind the gap 100, after an odd sweep. -/
theorem single_100_after_odd (a e : Nat) (L : Tape) :
    steps (4 * e + 16) ⟨cons false (cons false (rep (e + 1) [true, false] (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))))), blank, .F⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons false (rep (e) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))))))))), blank, .F⟩ := by
  have hn : 6 + ((e) * 2 + (4 + (0 + ((e) * 2 + (6))))) = 4 * e + 16 := by omega
  have h0 : steps 6 ⟨cons false (cons false (rep (e + 1) [true, false] (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))))), blank, .F⟩ = some ⟨rep (e) [true, false] (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .B⟩ = some ⟨L, app [false] (app [true, false] R), .B⟩ := fun _ _ => rfl
  have h1 : steps ((e) * 2) ⟨rep (e) [true, false] (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ = some ⟨cons false (cons false (cons true (rep (a + 1) [true, false] (L)))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ :=
    cross_l trans c1 (e) (cons false (cons false (cons true (rep (a + 1) [true, false] (L))))) (cons false (cons true (cons false (cons true (cons false (blank))))))
  have h2 : steps 4 ⟨cons false (cons false (cons true (rep (a + 1) [true, false] (L)))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ = some ⟨cons false (cons true (cons true (rep (a + 1) [true, false] (L)))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ := rfl
  have h3 : steps 0 ⟨cons false (cons true (cons true (rep (a + 1) [true, false] (L)))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ = some ⟨cons false (cons true (cons true (rep (a + 1) [true, false] (L)))), rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))) = rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))) from
      rep_rotate (e) [false] [true, false] [false, true] rfl (cons false (cons true (cons false (cons true (cons false (blank))))))]
  have c4 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h4 : steps ((e) * 2) ⟨cons false (cons true (cons true (rep (a + 1) [true, false] (L)))), rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ = some ⟨rep (e) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .D⟩ :=
    cross_r trans c4 (e) (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))) (cons false (cons false (cons true (cons false (cons true (cons false (blank)))))))
  have h5 : steps 6 ⟨rep (e) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .D⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons false (rep (e) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

/-- A whole sweep with one counter behind the gap 110. -/
theorem single_110_end (a e : Nat) (L : Tape) :
    steps (4 * e + 17) ⟨cons false (rep (e + 1) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))), blank, .F⟩ = some ⟨cons false (cons false (cons true (rep (e + 1) [false, true] (cons false (cons true (cons false (cons false (rep (a + 1) [true, false] (L))))))))), blank, .F⟩ := by
  have hn : 2 + (0 + ((e + 1) * 2 + (8 + (0 + ((e + 1) * 2 + (3)))))) = 4 * e + 17 := by omega
  have h0 : steps 2 ⟨cons false (rep (e + 1) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))), blank, .F⟩ = some ⟨cons false (rep (e + 1) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (e + 1) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .C⟩ = some ⟨rep (e + 1) [false, true] (cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (e + 1) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))) = rep (e + 1) [false, true] (cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))) from
      rep_rotate (e + 1) [false] [true, false] [false, true] rfl (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((e + 1) * 2) ⟨rep (e + 1) [false, true] (cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .C⟩ = some ⟨cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .C⟩ :=
    cross_l trans c2 (e + 1) (cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L)))))) (cons false (blank))
  have h3 : steps 8 ⟨cons false (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (rep (a + 1) [true, false] (L))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .E⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons true (cons false (cons false (rep (a + 1) [true, false] (L))))), cons true (rep (e + 1) [false, true] (cons false (blank))), .E⟩ = some ⟨cons false (cons true (cons false (cons false (rep (a + 1) [true, false] (L))))), rep (e + 1) [true, false] (cons true (cons false (blank))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (e + 1) [false, true] (cons false (blank))) = rep (e + 1) [true, false] (cons true (cons false (blank))) from
      rep_rotate (e + 1) [true] [false, true] [true, false] rfl (cons false (blank))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [false, true] L), R, .E⟩ := fun _ _ => rfl
  have h5 : steps ((e + 1) * 2) ⟨cons false (cons true (cons false (cons false (rep (a + 1) [true, false] (L))))), rep (e + 1) [true, false] (cons true (cons false (blank))), .E⟩ = some ⟨rep (e + 1) [false, true] (cons false (cons true (cons false (cons false (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .E⟩ :=
    cross_r trans c5 (e + 1) (cons false (cons true (cons false (cons false (rep (a + 1) [true, false] (L)))))) (cons true (cons false (blank)))
  have h6 : steps 3 ⟨rep (e + 1) [false, true] (cons false (cons true (cons false (cons false (rep (a + 1) [true, false] (L)))))), cons true (cons false (blank)), .E⟩ = some ⟨cons false (cons false (cons true (rep (e + 1) [false, true] (cons false (cons true (cons false (cons false (rep (a + 1) [true, false] (L))))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- A whole sweep with one counter behind the gap 110, after an odd sweep. -/
theorem single_110_after_odd (a e : Nat) (L : Tape) :
    steps (4 * e + 18) ⟨cons false (cons false (rep (e + 1) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))))), blank, .F⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons false (rep (e) [true, false] (cons true (cons false (cons false (rep (a + 1) [true, false] (L))))))))))), blank, .F⟩ := by
  have hn : 6 + ((e) * 2 + (6 + (0 + ((e) * 2 + (6))))) = 4 * e + 18 := by omega
  have h0 : steps 6 ⟨cons false (cons false (rep (e + 1) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))))), blank, .F⟩ = some ⟨rep (e) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .B⟩ = some ⟨L, app [false] (app [true, false] R), .B⟩ := fun _ _ => rfl
  have h1 : steps ((e) * 2) ⟨rep (e) [true, false] (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ = some ⟨cons false (cons true (cons true (rep (a + 1) [true, false] (L)))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ :=
    cross_l trans c1 (e) (cons false (cons true (cons true (rep (a + 1) [true, false] (L))))) (cons false (cons true (cons false (cons true (cons false (blank))))))
  have h2 : steps 6 ⟨cons false (cons true (cons true (rep (a + 1) [true, false] (L)))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ = some ⟨cons true (cons false (cons false (rep (a + 1) [true, false] (L)))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ := rfl
  have h3 : steps 0 ⟨cons true (cons false (cons false (rep (a + 1) [true, false] (L)))), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ = some ⟨cons true (cons false (cons false (rep (a + 1) [true, false] (L)))), rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))) = rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))) from
      rep_rotate (e) [false] [true, false] [false, true] rfl (cons false (cons true (cons false (cons true (cons false (blank))))))]
  have c4 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h4 : steps ((e) * 2) ⟨cons true (cons false (cons false (rep (a + 1) [true, false] (L)))), rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ = some ⟨rep (e) [true, false] (cons true (cons false (cons false (rep (a + 1) [true, false] (L))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .D⟩ :=
    cross_r trans c4 (e) (cons true (cons false (cons false (rep (a + 1) [true, false] (L))))) (cons false (cons false (cons true (cons false (cons true (cons false (blank)))))))
  have h5 : steps 6 ⟨rep (e) [true, false] (cons true (cons false (cons false (rep (a + 1) [true, false] (L))))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .D⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons false (rep (e) [true, false] (cons true (cons false (cons false (rep (a + 1) [true, false] (L))))))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

/-- A whole sweep with one counter behind the gap wall (no marker left). -/
theorem single_wall_end (e : Nat) :
    steps (4 * e + 15) ⟨cons false (rep (e + 1) [true, false] (blank)), blank, .F⟩ = some ⟨cons false (cons false (cons true (rep (e + 1) [false, true] (cons false (cons false (cons true (blank))))))), blank, .F⟩ := by
  have hn : 2 + (0 + ((e + 1) * 2 + (6 + (0 + ((e + 1) * 2 + (3)))))) = 4 * e + 15 := by omega
  have h0 : steps 2 ⟨cons false (rep (e + 1) [true, false] (blank)), blank, .F⟩ = some ⟨cons false (rep (e + 1) [true, false] (blank)), cons true (cons false (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (e + 1) [true, false] (blank)), cons true (cons false (blank)), .C⟩ = some ⟨rep (e + 1) [false, true] (cons false (blank)), cons true (cons false (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (e + 1) [true, false] (blank)) = rep (e + 1) [false, true] (cons false (blank)) from
      rep_rotate (e + 1) [false] [true, false] [false, true] rfl (blank)]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((e + 1) * 2) ⟨rep (e + 1) [false, true] (cons false (blank)), cons true (cons false (blank)), .C⟩ = some ⟨cons false (blank), cons true (rep (e + 1) [false, true] (cons false (blank))), .C⟩ :=
    cross_l trans c2 (e + 1) (cons false (blank)) (cons false (blank))
  have h3 : steps 6 ⟨cons false (blank), cons true (rep (e + 1) [false, true] (cons false (blank))), .C⟩ = some ⟨cons false (cons false (cons true (blank))), cons true (rep (e + 1) [false, true] (cons false (blank))), .E⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons false (cons true (blank))), cons true (rep (e + 1) [false, true] (cons false (blank))), .E⟩ = some ⟨cons false (cons false (cons true (blank))), rep (e + 1) [true, false] (cons true (cons false (blank))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (e + 1) [false, true] (cons false (blank))) = rep (e + 1) [true, false] (cons true (cons false (blank))) from
      rep_rotate (e + 1) [true] [false, true] [true, false] rfl (cons false (blank))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [false, true] L), R, .E⟩ := fun _ _ => rfl
  have h5 : steps ((e + 1) * 2) ⟨cons false (cons false (cons true (blank))), rep (e + 1) [true, false] (cons true (cons false (blank))), .E⟩ = some ⟨rep (e + 1) [false, true] (cons false (cons false (cons true (blank)))), cons true (cons false (blank)), .E⟩ :=
    cross_r trans c5 (e + 1) (cons false (cons false (cons true (blank)))) (cons true (cons false (blank)))
  have h6 : steps 3 ⟨rep (e + 1) [false, true] (cons false (cons false (cons true (blank)))), cons true (cons false (blank)), .E⟩ = some ⟨cons false (cons false (cons true (rep (e + 1) [false, true] (cons false (cons false (cons true (blank))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- A whole sweep with one counter behind the gap wall (no marker left), after an odd sweep. -/
theorem single_wall_after_odd (e : Nat) :
    steps (4 * e + 16) ⟨cons false (cons false (rep (e + 1) [true, false] (blank))), blank, .F⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons false (rep (e) [true, false] (cons false (cons true (blank))))))))), blank, .F⟩ := by
  have hn : 6 + ((e) * 2 + (4 + (0 + ((e) * 2 + (6))))) = 4 * e + 16 := by omega
  have h0 : steps 6 ⟨cons false (cons false (rep (e + 1) [true, false] (blank))), blank, .F⟩ = some ⟨rep (e) [true, false] (blank), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .B⟩ = some ⟨L, app [false] (app [true, false] R), .B⟩ := fun _ _ => rfl
  have h1 : steps ((e) * 2) ⟨rep (e) [true, false] (blank), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .B⟩ = some ⟨blank, cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ :=
    cross_l trans c1 (e) (blank) (cons false (cons true (cons false (cons true (cons false (blank))))))
  have h2 : steps 4 ⟨blank, cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .B⟩ = some ⟨cons false (cons true (blank)), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ := rfl
  have h3 : steps 0 ⟨cons false (cons true (blank)), cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ = some ⟨cons false (cons true (blank)), rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (e) [true, false] (cons false (cons true (cons false (cons true (cons false (blank))))))) = rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))) from
      rep_rotate (e) [false] [true, false] [false, true] rfl (cons false (cons true (cons false (cons true (cons false (blank))))))]
  have c4 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have h4 : steps ((e) * 2) ⟨cons false (cons true (blank)), rep (e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (blank))))))), .D⟩ = some ⟨rep (e) [true, false] (cons false (cons true (blank))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .D⟩ :=
    cross_r trans c4 (e) (cons false (cons true (blank))) (cons false (cons false (cons true (cons false (cons true (cons false (blank)))))))
  have h5 : steps 6 ⟨rep (e) [true, false] (cons false (cons true (blank))), cons false (cons false (cons true (cons false (cons true (cons false (blank)))))), .D⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons false (rep (e) [true, false] (cons false (cons true (blank))))))))), blank, .F⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

end H37222
