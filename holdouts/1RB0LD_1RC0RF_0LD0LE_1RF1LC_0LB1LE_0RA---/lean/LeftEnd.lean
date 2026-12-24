import Wide

/-! # 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---: the trips whose carry reaches the left end

The local lemmas below are proved by symbolic runs (`tools/py/bbtools/symtm.py`); the inductions follow them.  Written by the folder's `py/left_end.py`; do not edit by hand. -/

namespace H18251

open TM

/-- The window `011011 C>` passes two copies of `010`. -/
theorem two (L R : Tape) :
    steps (28) ⟨cons true (cons true (cons false (cons true (cons true (cons false (L)))))), cons false (cons true (cons false (cons false (cons true (cons false (R)))))), .C⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))))))), R, .C⟩ := by
  have hn : 28 = 28 := by omega
  have h0 : steps 28 ⟨cons true (cons true (cons false (cons true (cons true (cons false (L)))))), cons false (cons true (cons false (cons false (cons true (cons false (R)))))), .C⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))))))), R, .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Its last part passes `10`. -/
theorem ten (L R : Tape) :
    steps (14) ⟨cons true (cons true (cons false (cons true (L)))), cons true (cons false (R)), .C⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (L)))))), R, .C⟩ := by
  have hn : 14 = 14 := by omega
  have h0 : steps 14 ⟨cons true (cons true (cons false (cons true (L)))), cons true (cons false (R)), .C⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (L)))))), R, .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The window passes one copy of `010` and a digit 0 of any width; a copy moves from the right of the digit to its left. -/
theorem odd (e : Nat) (L R : Tape) :
    steps (6 * e + 34) ⟨cons true (cons true (cons false (cons true (cons true (cons false (L)))))), cons false (cons true (cons false (rep (e) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))))), .C⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (rep (e) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (L))))))))))))))))), R, .C⟩ := by
  have hn : 8 + (0 + ((e) * 6 + (26))) = 6 * e + 34 := by omega
  have h0 : steps 8 ⟨cons true (cons true (cons false (cons true (cons true (cons false (L)))))), cons false (cons true (cons false (rep (e) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (cons true (cons false (L)))))), cons false (cons true (cons false (rep (e) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))))), .F⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (cons false (cons false (cons true (cons false (L)))))), cons false (cons true (cons false (rep (e) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))))), .F⟩ = some ⟨cons false (cons true (cons false (cons false (cons true (cons false (L)))))), rep (e) [false, true, false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))))), .F⟩ := by
    simp only [steps_zero, show cons false (cons true (cons false (rep (e) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))))) = rep (e) [false, true, false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))))) from
      rep_rotate (e) [false, true, false] [true, false, true, false] [false, true, false, true] rfl (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))]
  have c2 : ∀ L R : Tape, steps 6 ⟨app [] L, app [false, true, false, true] R, .F⟩ = some ⟨app [] (app [false, true, false, true] L), R, .F⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 6) ⟨(L), rep n [false, true, false, true] R, .F⟩ = some ⟨(rep n [false, true, false, true] L), R, .F⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((e) * 6) ⟨cons false (cons true (cons false (cons false (cons true (cons false (L)))))), rep (e) [false, true, false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))))), .F⟩ = some ⟨rep (e) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (L))))))), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))), .F⟩ :=
    g2 (e) (cons false (cons true (cons false (cons false (cons true (cons false (L))))))) (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))))
  have h3 : steps 26 ⟨rep (e) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (L))))))), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))), .F⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (rep (e) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (L))))))))))))))))), R, .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- The right end after an odd number of copies: the last block gains three copies. -/
theorem endOdd (L R : Tape) :
    steps (36) ⟨cons true (cons true (cons false (cons true (cons true (cons false (L)))))), cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons false (cons false (R))))))))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))))))), cons false (cons false (cons false (R))), .F⟩ := by
  have hn : 36 = 36 := by omega
  have h0 : steps 36 ⟨cons true (cons true (cons false (cons true (cons true (cons false (L)))))), cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons false (cons false (R))))))))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))))))), cons false (cons false (cons false (R))), .F⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The right end after an even number of copies: the last block gains two copies, and a digit 1 with a block of one copy is new. -/
theorem endEven (L R : Tape) :
    steps (22) ⟨cons true (cons true (cons false (cons true (cons true (cons false (L)))))), cons false (cons true (cons false (cons false (cons false (cons false (cons false (cons false (cons false (R))))))))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))))), cons false (cons false (cons false (cons false (cons false (R))))), .F⟩ := by
  have hn : 22 = 22 := by omega
  have h0 : steps 22 ⟨cons true (cons true (cons false (cons true (cons true (cons false (L)))))), cons false (cons true (cons false (cons false (cons false (cons false (cons false (cons false (cons false (R))))))))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (L)))))))))), cons false (cons false (cons false (cons false (cons false (R))))), .F⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The carry finds only blank tape. -/
theorem s1 (L R : Tape) :
    steps (30) ⟨cons true (cons false (cons false (cons false (cons false (L))))), cons false (cons false (R)), .B⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons true (L))))))), R, .C⟩ := by
  have hn : 30 = 30 := by omega
  have h0 : steps 30 ⟨cons true (cons false (cons false (cons false (cons false (L))))), cons false (cons false (R)), .B⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons true (L))))))), R, .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The carry finds a digit 3 with blank tape on its left. -/
theorem s1D (e : Nat) (L R : Tape) :
    steps (10 * e + 42) ⟨cons true (cons false (cons false (rep (e) [false, true, false, true] (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))))), cons false (cons false (R)), .B⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (rep (e) [false, true, false, true] (cons false (cons true (cons false (cons true (cons true (L)))))))))))), R, .C⟩ := by
  have hn : 6 + (0 + ((e) * 4 + (16 + (0 + ((e) * 6 + (20)))))) = 10 * e + 42 := by omega
  have h0 : steps 6 ⟨cons true (cons false (cons false (rep (e) [false, true, false, true] (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))))), cons false (cons false (R)), .B⟩ = some ⟨cons true (rep (e) [false, true, false, true] (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (e) [false, true, false, true] (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ = some ⟨rep (e) [true, false, true, false] (cons true (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ := by
    simp only [steps_zero, show cons true (rep (e) [false, true, false, true] (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))) = rep (e) [true, false, true, false] (cons true (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))) from
      rep_rotate (e) [true] [false, true, false, true] [true, false, true, false] rfl (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [true, false, true, false] L, app [false] R, .C⟩ = some ⟨L, app [false] (app [true, false, true, false] R), .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false, true, false] L, (cons false (R)), .C⟩ = some ⟨L, (cons false (rep n [true, false, true, false] R)), .C⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((e) * 4) ⟨rep (e) [true, false, true, false] (cons true (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))), cons false (cons false (cons true (cons false (R)))), .C⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (cons false (cons false (L))))))), cons false (rep (e) [true, false, true, false] (cons false (cons true (cons false (R))))), .C⟩ :=
    g2 (e) (cons true (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))) (cons false (cons true (cons false (R))))
  have h3 : steps 16 ⟨cons true (cons true (cons true (cons false (cons false (cons false (cons false (L))))))), cons false (rep (e) [true, false, true, false] (cons false (cons true (cons false (R))))), .C⟩ = some ⟨cons false (cons true (cons false (cons true (cons true (L))))), cons false (cons true (cons false (rep (e) [true, false, true, false] (cons false (cons true (cons false (R))))))), .F⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons true (cons false (cons true (cons true (L))))), cons false (cons true (cons false (rep (e) [true, false, true, false] (cons false (cons true (cons false (R))))))), .F⟩ = some ⟨cons false (cons true (cons false (cons true (cons true (L))))), rep (e) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (R))))))), .F⟩ := by
    simp only [steps_zero, show cons false (cons true (cons false (rep (e) [true, false, true, false] (cons false (cons true (cons false (R))))))) = rep (e) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (R))))))) from
      rep_rotate (e) [false, true, false] [true, false, true, false] [false, true, false, true] rfl (cons false (cons true (cons false (R))))]
  have c5 : ∀ L R : Tape, steps 6 ⟨app [] L, app [false, true, false, true] R, .F⟩ = some ⟨app [] (app [false, true, false, true] L), R, .F⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 6) ⟨(L), rep n [false, true, false, true] R, .F⟩ = some ⟨(rep n [false, true, false, true] L), R, .F⟩ := fun n => cross_r trans c5 n
  have h5 : steps ((e) * 6) ⟨cons false (cons true (cons false (cons true (cons true (L))))), rep (e) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (R))))))), .F⟩ = some ⟨rep (e) [false, true, false, true] (cons false (cons true (cons false (cons true (cons true (L)))))), cons false (cons true (cons false (cons false (cons true (cons false (R)))))), .F⟩ :=
    g5 (e) (cons false (cons true (cons false (cons true (cons true (L)))))) (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))
  have h6 : steps 20 ⟨rep (e) [false, true, false, true] (cons false (cons true (cons false (cons true (cons true (L)))))), cons false (cons true (cons false (cons false (cons true (cons false (R)))))), .F⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (rep (e) [false, true, false, true] (cons false (cons true (cons false (cons true (cons true (L)))))))))))), R, .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- The carry finds the prefix 1 and a digit 1 directly behind it. -/
theorem s2 (e : Nat) (L R : Tape) :
    steps (32 * e + 63) ⟨cons true (cons false (cons false (rep (e) [false, true, false, true] (cons true (cons false (cons false (cons false (cons false (L))))))))), cons false (cons false (cons false (cons true (cons false (R))))), .B⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (rep (e) [true, false, true, false] (cons true (L)))))))))))))), R, .C⟩ := by
  have hn : 6 + (0 + ((e) * 4 + (14 + (0 + ((e) * 28 + (43)))))) = 32 * e + 63 := by omega
  have h0 : steps 6 ⟨cons true (cons false (cons false (rep (e) [false, true, false, true] (cons true (cons false (cons false (cons false (cons false (L))))))))), cons false (cons false (cons false (cons true (cons false (R))))), .B⟩ = some ⟨cons true (rep (e) [false, true, false, true] (cons true (cons false (cons false (cons false (cons false (L))))))), cons false (cons false (cons true (cons false (cons false (cons true (cons false (R))))))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (e) [false, true, false, true] (cons true (cons false (cons false (cons false (cons false (L))))))), cons false (cons false (cons true (cons false (cons false (cons true (cons false (R))))))), .C⟩ = some ⟨rep (e) [true, false, true, false] (cons true (cons true (cons false (cons false (cons false (cons false (L))))))), cons false (cons false (cons true (cons false (cons false (cons true (cons false (R))))))), .C⟩ := by
    simp only [steps_zero, show cons true (rep (e) [false, true, false, true] (cons true (cons false (cons false (cons false (cons false (L))))))) = rep (e) [true, false, true, false] (cons true (cons true (cons false (cons false (cons false (cons false (L))))))) from
      rep_rotate (e) [true] [false, true, false, true] [true, false, true, false] rfl (cons true (cons false (cons false (cons false (cons false (L))))))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [true, false, true, false] L, app [false] R, .C⟩ = some ⟨L, app [false] (app [true, false, true, false] R), .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false, true, false] L, (cons false (R)), .C⟩ = some ⟨L, (cons false (rep n [true, false, true, false] R)), .C⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((e) * 4) ⟨rep (e) [true, false, true, false] (cons true (cons true (cons false (cons false (cons false (cons false (L))))))), cons false (cons false (cons true (cons false (cons false (cons true (cons false (R))))))), .C⟩ = some ⟨cons true (cons true (cons false (cons false (cons false (cons false (L)))))), cons false (rep (e) [true, false, true, false] (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))), .C⟩ :=
    g2 (e) (cons true (cons true (cons false (cons false (cons false (cons false (L))))))) (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))
  have h3 : steps 14 ⟨cons true (cons true (cons false (cons false (cons false (cons false (L)))))), cons false (rep (e) [true, false, true, false] (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))), .C⟩ = some ⟨cons true (cons false (cons true (cons true (L)))), cons false (cons true (cons false (rep (e) [true, false, true, false] (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))), .B⟩ := rfl
  have h4 : steps 0 ⟨cons true (cons false (cons true (cons true (L)))), cons false (cons true (cons false (rep (e) [true, false, true, false] (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (L)))), rep (e) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))), .B⟩ := by
    simp only [steps_zero, show cons false (cons true (cons false (rep (e) [true, false, true, false] (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))) = rep (e) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))) from
      rep_rotate (e) [false, true, false] [true, false, true, false] [false, true, false, true] rfl (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))]
  have c5 : ∀ L R : Tape, steps 28 ⟨app [true, false, true] L, app [false, true, false, true] R, .B⟩ = some ⟨app [true, false, true] (app [true, false, true, false] L), R, .B⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 28) ⟨(cons true (cons false (cons true (L)))), rep n [false, true, false, true] R, .B⟩ = some ⟨(cons true (cons false (cons true (rep n [true, false, true, false] L)))), R, .B⟩ := fun n => cross_r trans c5 n
  have h5 : steps ((e) * 28) ⟨cons true (cons false (cons true (cons true (L)))), rep (e) [false, true, false, true] (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))), .B⟩ = some ⟨cons true (cons false (cons true (rep (e) [true, false, true, false] (cons true (L))))), cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))), .B⟩ :=
    g5 (e) (cons true (L)) (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))))
  have h6 : steps 43 ⟨cons true (cons false (cons true (rep (e) [true, false, true, false] (cons true (L))))), cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))), .B⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons false (rep (e) [true, false, true, false] (cons true (L)))))))))))))), R, .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- The carry finds a digit 1 of width e + 1 with blank tape on its left. -/
theorem s3 (e : Nat) (L R : Tape) :
    steps (10 * e + 40) ⟨cons true (cons false (cons false (cons false (cons true (cons false (cons true (rep (e) [false, true, false, true] (cons false (cons false (L)))))))))), cons false (cons false (R)), .B⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons true (rep (e) [false, true, false, true] (cons false (cons true (cons true (L)))))))))))), R, .C⟩ := by
  have hn : 8 + (0 + ((e) * 4 + (10 + (0 + ((e) * 6 + (22)))))) = 10 * e + 40 := by omega
  have h0 : steps 8 ⟨cons true (cons false (cons false (cons false (cons true (cons false (cons true (rep (e) [false, true, false, true] (cons false (cons false (L)))))))))), cons false (cons false (R)), .B⟩ = some ⟨cons true (cons false (cons true (rep (e) [false, true, false, true] (cons false (cons false (L)))))), cons false (cons true (cons false (cons false (cons true (cons false (R)))))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons false (cons true (rep (e) [false, true, false, true] (cons false (cons false (L)))))), cons false (cons true (cons false (cons false (cons true (cons false (R)))))), .C⟩ = some ⟨rep (e) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (L)))))), cons false (cons true (cons false (cons false (cons true (cons false (R)))))), .C⟩ := by
    simp only [steps_zero, show cons true (cons false (cons true (rep (e) [false, true, false, true] (cons false (cons false (L)))))) = rep (e) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (L)))))) from
      rep_rotate (e) [true, false, true] [false, true, false, true] [true, false, true, false] rfl (cons false (cons false (L)))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [true, false, true, false] L, app [false] R, .C⟩ = some ⟨L, app [false] (app [true, false, true, false] R), .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, false, true, false] L, (cons false (R)), .C⟩ = some ⟨L, (cons false (rep n [true, false, true, false] R)), .C⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((e) * 4) ⟨rep (e) [true, false, true, false] (cons true (cons false (cons true (cons false (cons false (L)))))), cons false (cons true (cons false (cons false (cons true (cons false (R)))))), .C⟩ = some ⟨cons true (cons false (cons true (cons false (cons false (L))))), cons false (rep (e) [true, false, true, false] (cons true (cons false (cons false (cons true (cons false (R))))))), .C⟩ :=
    g2 (e) (cons true (cons false (cons true (cons false (cons false (L)))))) (cons true (cons false (cons false (cons true (cons false (R))))))
  have h3 : steps 10 ⟨cons true (cons false (cons true (cons false (cons false (L))))), cons false (rep (e) [true, false, true, false] (cons true (cons false (cons false (cons true (cons false (R))))))), .C⟩ = some ⟨cons false (cons true (cons true (L))), cons false (cons true (cons false (rep (e) [true, false, true, false] (cons true (cons false (cons false (cons true (cons false (R))))))))), .A⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons true (cons true (L))), cons false (cons true (cons false (rep (e) [true, false, true, false] (cons true (cons false (cons false (cons true (cons false (R))))))))), .A⟩ = some ⟨cons false (cons true (cons true (L))), rep (e) [false, true, false, true] (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))), .A⟩ := by
    simp only [steps_zero, show cons false (cons true (cons false (rep (e) [true, false, true, false] (cons true (cons false (cons false (cons true (cons false (R))))))))) = rep (e) [false, true, false, true] (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))) from
      rep_rotate (e) [false, true, false] [true, false, true, false] [false, true, false, true] rfl (cons true (cons false (cons false (cons true (cons false (R))))))]
  have c5 : ∀ L R : Tape, steps 6 ⟨app [] L, app [false, true, false, true] R, .A⟩ = some ⟨app [] (app [false, true, false, true] L), R, .A⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 6) ⟨(L), rep n [false, true, false, true] R, .A⟩ = some ⟨(rep n [false, true, false, true] L), R, .A⟩ := fun n => cross_r trans c5 n
  have h5 : steps ((e) * 6) ⟨cons false (cons true (cons true (L))), rep (e) [false, true, false, true] (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R))))))))), .A⟩ = some ⟨rep (e) [false, true, false, true] (cons false (cons true (cons true (L)))), cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))), .A⟩ :=
    g5 (e) (cons false (cons true (cons true (L)))) (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))
  have h6 : steps 22 ⟨rep (e) [false, true, false, true] (cons false (cons true (cons true (L)))), cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))), .A⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons true (rep (e) [false, true, false, true] (cons false (cons true (cons true (L)))))))))))), R, .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-! ## The sweep from the left end to the right end

When the carry reaches the left end, the head does not turn as in `tripd_A` and `tripd_B`.  It turns into the window
`011011 C>` (`Win`), which passes the blocks two copies at a time.  Every digit takes one copy from its right to its
left.  Which copies are left over at the right end decides whether a new digit is made there. -/

/-- The window `L 0 1 1 0 1 1 C> R`. -/
def Win (L R : Tape) : Config :=
  ⟨cons true (cons true (cons false (cons true (cons true (cons false L))))), R, .C⟩

theorem win_two (h : Nat) : ∀ (c : Nat) (L R : Tape),
    Reach (Win (rep c [false, true, false] L) (rep (2 * h) [false, true, false] R))
      (Win (rep (c + 2 * h) [false, true, false] L) R) := by
  induction h with
  | zero => intro c L R; exact Reach.refl _
  | succ h ih =>
    intro c L R
    have h1 := two (rep c [false, true, false] L) (rep (2 * h) [false, true, false] R)
    have h2 := ih (c + 2) L R
    have e : rep (c + 2) [false, true, false] L = rep 2 [false, true, false] (rep c [false, true, false] L) := by
      rw [Nat.add_comm, rep_add]
    rw [e] at h2
    have e' : c + 2 * (h + 1) = c + 2 + 2 * h := by omega
    rw [e']
    exact (Reach.of_steps h1).trans h2

theorem ten_many (k : Nat) : ∀ (L R : Tape),
    Reach ⟨cons true (cons true (cons false (cons true L))), rep k [true, false, true, false] R, .C⟩
      ⟨cons true (cons true (cons false (cons true (rep k [true, false, true, false] L)))), R, .C⟩ := by
  induction k with
  | zero => intro L R; exact Reach.refl _
  | succ k ih =>
    intro L R
    have h1 := ten L (cons true (cons false (rep k [true, false, true, false] R)))
    have h2 := ten (cons true (cons false L)) (rep k [true, false, true, false] R)
    have h3 := ih (cons true (cons false (cons true (cons false L)))) R
    have e := rep_app_comm k [true, false, true, false] L
    simp only [app_cons, app_nil] at e
    rw [e] at h3
    exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans h3)

/-- A digit 0 of width `e` on the left of the head. -/
def Dig0 (e : Nat) (L : Tape) : Tape := cons true (rep e [false, true, false, true] L)

/-- The window at a digit with no odd copy in front of it. -/
theorem even_digit (e : Nat) (L R : Tape) :
    Reach (Win L (rep e [true, false, true, false] (cons true (rep 1 [false, true, false] R))))
      (Win (Dig0 e (rep 1 [false, true, false] L)) R) := by
  have h1 := ten_many e (cons true (cons false L)) (cons true (cons false (cons true (cons false R))))
  have h2 := ten (rep e [true, false, true, false] (cons true (cons false L))) (cons true (cons false R))
  have h3 := ten (cons true (cons false (rep e [true, false, true, false] (cons true (cons false L))))) R
  have r : cons true (cons false (rep e [true, false, true, false] (cons true (cons false L))))
      = cons true (rep e [false, true, false, true] (cons false (cons true (cons false L)))) :=
    congrArg (cons true) (rep_rotate e [false] [true, false, true, false] [false, true, false, true] rfl
      (cons true (cons false L)))
  rw [r] at h3
  rw [r] at h2
  exact h1.trans ((Reach.of_steps h2).trans (Reach.of_steps h3))

/-- The window at a digit with one odd copy in front of it. -/
theorem odd_digit (e : Nat) (L R : Tape) :
    Reach (Win L (rep 1 [false, true, false] (rep e [true, false, true, false] (cons true (rep 2 [false, true, false] R)))))
      (Win (rep 1 [false, true, false] (Dig0 e (rep 2 [false, true, false] L))) R) :=
  Reach.of_steps (odd e L R)

/-- The tape at the right end after the sweep.  The first block has `k` copies in all (`k + x` in the last one),
of which `j` (and `x`) are still in front of the window; only the parity of these matters. -/
def Fin3 : List (Nat × Nat) → Nat → Nat → Nat → Tape → Tape
  | [], k, j, x, L =>
    if (j + x) % 2 = 0 then rep 1 [false, true, false] (cons false (rep (k + x + 2) [false, true, false] L))
    else rep (k + x + 3) [false, true, false] L
  | (b, e) :: es, k, j, x, L =>
    Fin3 es 1 (if (j + b) % 2 = 0 then 1 else 0) x (Dig0 e (rep (k + b + 1) [false, true, false] L))

theorem blanks (n : Nat) : rep n [false] blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; exact cons_false_blank

theorem sweep (es : List (Nat × Nat)) : ∀ (c j x : Nat) (L : Tape),
    Reach (Win (rep c [false, true, false] L)
        (rep j [false, true, false] (RDx es (rep x [false, true, false] (cons false (cons true blank))))))
      ⟨Fin3 es (c + j) j x L, blank, .F⟩ := by
  induction es with
  | nil =>
    intro c j x L
    show Reach (Win _ (rep j [false, true, false] (rep x [false, true, false] _))) _
    rw [← rep_add]
    by_cases hp : (j + x) % 2 = 0
    · obtain ⟨h, hh⟩ : ∃ h, j + x = 2 * h := ⟨(j + x) / 2, by omega⟩
      have h1 := win_two h c L (cons false (cons true blank))
      have h2 := endEven (rep (c + 2 * h) [false, true, false] L) blank
      have b7 : cons false (cons false (cons false (cons false (cons false (cons false (cons false blank)))))) = blank :=
        blanks 7
      have b5 : cons false (cons false (cons false (cons false (cons false blank)))) = blank := blanks 5
      rw [b7, b5] at h2
      have hF : Fin3 [] (c + j) j x L
          = rep 1 [false, true, false] (cons false (rep (2 + (c + 2 * h)) [false, true, false] L)) := by
        simp only [Fin3, hp, ite_true, show c + j + x + 2 = 2 + (c + 2 * h) by omega]
      rw [hh, hF, rep_add]
      exact h1.trans (Reach.of_steps h2)
    · obtain ⟨h, hh⟩ : ∃ h, j + x = 2 * h + 1 := ⟨(j + x) / 2, by omega⟩
      have h1 := win_two h c L (rep 1 [false, true, false] (cons false (cons true blank)))
      have h2 := endOdd (rep (c + 2 * h) [false, true, false] L) blank
      have b4 : cons false (cons false (cons false (cons false blank))) = blank := blanks 4
      have b3 : cons false (cons false (cons false blank)) = blank := blanks 3
      rw [b4, b3] at h2
      have hF : Fin3 [] (c + j) j x L = rep (4 + (c + 2 * h)) [false, true, false] L := by
        simp only [Fin3, hp, ite_false, show c + j + x + 3 = 4 + (c + 2 * h) by omega]
      rw [hh, hF, rep_add, rep_add]
      exact h1.trans (Reach.of_steps h2)
  | cons p es ih =>
    intro c j x L
    obtain ⟨b, e⟩ := p
    show Reach (Win _ (rep j [false, true, false] (rep b [false, true, false] (rep e [true, false, true, false]
      (cons true (rep 2 [false, true, false] (RDx es _))))))) _
    rw [← rep_add]
    by_cases hp : (j + b) % 2 = 0
    · obtain ⟨h, hh⟩ : ∃ h, j + b = 2 * h := ⟨(j + b) / 2, by omega⟩
      have h1 := win_two h c L (rep e [true, false, true, false] (cons true (rep 2 [false, true, false]
        (RDx es (rep x [false, true, false] (cons false (cons true blank)))))))
      have h2 := even_digit e (rep (c + 2 * h) [false, true, false] L) (rep 1 [false, true, false]
        (RDx es (rep x [false, true, false] (cons false (cons true blank)))))
      have h3 := ih 0 1 x (Dig0 e (rep 1 [false, true, false] (rep (c + 2 * h) [false, true, false] L)))
      have hF : Fin3 ((b, e) :: es) (c + j) j x L
          = Fin3 es (0 + 1) 1 x (Dig0 e (rep (1 + (c + 2 * h)) [false, true, false] L)) := by
        simp only [Fin3, hp, ite_true, show c + j + b + 1 = 1 + (c + 2 * h) by omega]
      rw [hh, hF, rep_add]
      exact h1.trans (h2.trans h3)
    · obtain ⟨h, hh⟩ : ∃ h, j + b = 2 * h + 1 := ⟨(j + b) / 2, by omega⟩
      have h1 := win_two h c L (rep 1 [false, true, false] (rep e [true, false, true, false] (cons true
        (rep 2 [false, true, false] (RDx es (rep x [false, true, false] (cons false (cons true blank))))))))
      have h2 := odd_digit e (rep (c + 2 * h) [false, true, false] L)
        (RDx es (rep x [false, true, false] (cons false (cons true blank))))
      have h3 := ih 1 0 x (Dig0 e (rep 2 [false, true, false] (rep (c + 2 * h) [false, true, false] L)))
      have hF : Fin3 ((b, e) :: es) (c + j) j x L
          = Fin3 es (1 + 0) 0 x (Dig0 e (rep (2 + (c + 2 * h)) [false, true, false] L)) := by
        simp only [Fin3, hp, ite_false, show c + j + b + 1 = 2 + (c + 2 * h) by omega]
      rw [hh, hF, rep_add, rep_add]
      exact h1.trans (h2.trans h3)

/-! ## The four trips at the left end

`DLd es L` is the carried part as in `tripd_A`: blocks and digits 3, run-out pairs included.  The prefix of the list is
blank or a single `1`. -/

/-- Blank prefix, a first block: the prefix becomes 1. -/
theorem left_blank (es : List (Nat × Nat × Option Nat)) (x : Nat) :
    Reach ⟨rep (x + 1) [false, true, false] (DLd es blank), blank, .F⟩
      ⟨Fin3 (es.map flat) 0 0 x (cons true blank), blank, .F⟩ := by
  have h1 := to_digitd es x blank
  have h2 := s1 blank (RDx (es.map flat) (rep x [false, true, false] (cons false (cons true blank))))
  have b3 : cons false (cons false (cons false blank)) = blank := blanks 3
  rw [b3] at h2
  exact h1.trans ((Reach.of_steps h2).trans (sweep (es.map flat) 0 0 x (cons true blank)))

/-- Blank prefix, no first block, a digit 3: the prefix becomes 1 and the digit 0. -/
theorem left_digit3 (es : List (Nat × Nat × Option Nat)) (x e : Nat) :
    Reach ⟨rep (x + 1) [false, true, false] (DLd es (Wx 3 e blank)), blank, .F⟩
      ⟨Fin3 (es.map flat) 1 0 x (Dig0 e (cons true blank)), blank, .F⟩ := by
  have h1 := to_digitd es x (Wx 3 e blank)
  have h2 := s1D e blank (RDx (es.map flat) (rep x [false, true, false] (cons false (cons true blank))))
  have b3 : cons false (cons false (cons false blank)) = blank := blanks 3
  have r := rep_rotate e [false, true, false, true] [false, true, false, true] [false, true, false, true] rfl
    (cons true blank)
  simp only [app_cons, app_nil] at r
  rw [b3, ← r] at h2
  exact h1.trans ((Reach.of_steps h2).trans (sweep (es.map flat) 1 0 x (Dig0 e (cons true blank))))

/-- Blank prefix, no first block, a digit 1 of width `e + 1`: the prefix becomes 1 and the digit a 0 of width `e`. -/
theorem left_digit1 (es : List (Nat × Nat × Option Nat)) (x e : Nat) :
    Reach ⟨rep (x + 1) [false, true, false] (DLd es (Wx 1 (e + 1) blank)), blank, .F⟩
      ⟨Fin3 (es.map flat) 1 0 x (Dig0 e (cons true blank)), blank, .F⟩ := by
  have h1 := to_digitd es x (Wx 1 (e + 1) blank)
  have h2 := s3 e blank (RDx (es.map flat) (rep x [false, true, false] (cons false (cons true blank))))
  have b2 : cons false (cons false blank) = blank := blanks 2
  have r := rep_rotate e [false, true] [false, true, false, true] [false, true, false, true] rfl (cons true blank)
  simp only [app_cons, app_nil] at r
  rw [b2, ← r] at h2
  exact h1.trans ((Reach.of_steps h2).trans (sweep (es.map flat) 1 0 x (Dig0 e (cons true blank))))

/-- `s2` on blank tape, in the form the trips need. -/
theorem s2_blank (e : Nat) (R : Tape) :
    Reach ⟨cons true (cons false (Wx 1 e (cons true blank))), cons false (cons false (rep 1 [false, true, false] R)), .B⟩
      (Win (rep 2 [false, true, false] (Dig0 e blank)) R) := by
  have h := s2 e blank R
  have b4 : cons false (cons false (cons false (cons false blank))) = blank := blanks 4
  have r := rep_rotate e [true] [false, true, false, true] [true, false, true, false] rfl blank
  simp only [app_cons, app_nil] at r
  rw [b4, ← r] at h
  exact Reach.of_steps h

/-- Prefix 1, no first block, a digit 1: the prefix is used up and the digit becomes 0.  Here the block behind the digit
needs two copies; this is the case with carried digits. -/
theorem left_one (b w : Nat) (o : Option Nat) (es : List (Nat × Nat × Option Nat)) (x e : Nat) :
    Reach ⟨rep (x + 1) [false, true, false] (DLd ((b + 1, w, o) :: es) (Wx 1 e (cons true blank))), blank, .F⟩
      ⟨Fin3 (((b, w, o) :: es).map flat) 2 0 x (Dig0 e blank), blank, .F⟩ := by
  have h1 := to_digitd ((b + 1, w, o) :: es) x (Wx 1 e (cons true blank))
  have h3 := sweep (((b, w, o) :: es).map flat) 2 0 x (Dig0 e blank)
  cases o <;> exact h1.trans ((s2_blank e _).trans h3)

/-- The same without carried digits. -/
theorem left_one' (x e : Nat) :
    Reach ⟨rep (x + 2) [false, true, false] (Wx 1 e (cons true blank)), blank, .F⟩
      ⟨Fin3 [] 2 0 x (Dig0 e blank), blank, .F⟩ := by
  have h1 := to_digitd [] (x + 1) (Wx 1 e (cons true blank))
  exact h1.trans ((s2_blank e _).trans (sweep [] 2 0 x (Dig0 e blank)))

end H18251
