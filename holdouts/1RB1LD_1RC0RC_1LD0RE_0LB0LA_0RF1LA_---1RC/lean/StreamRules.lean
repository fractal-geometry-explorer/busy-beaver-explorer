import Machine

/-! # 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC: a trip right across the stream

Written by `py/stream_rules.py` (`bbtools.symtm.prove`). In each rule the head starts on the 0 in front of a run of 1s and stops when it first reaches the 0 after it; it never reads further right, and never goes further left than the cells shown. -/

namespace H106785

open TM

/-- phase C after 0001, a run of 2 ones -/
theorem cross_C0001_2 (L R : Tape) :
    steps (9) ⟨cons true (cons false (cons false (cons false (L)))), cons false (cons true (cons true (cons false (R)))), .C⟩ = some ⟨cons false (cons false (cons true (cons true (cons true (cons false (cons false (L))))))), cons false (R), .E⟩ := by
  have h0 : steps 9 ⟨cons true (cons false (cons false (cons false (L)))), cons false (cons true (cons true (cons false (R)))), .C⟩ = some ⟨cons false (cons false (cons true (cons true (cons true (cons false (cons false (L))))))), cons false (R), .E⟩ := rfl
  exact steps_congr trans (a := 9) (by omega) (h0)

/-- phase C after 0001, a run of 3 ones -/
theorem cross_C0001_3 (L R : Tape) :
    steps (12) ⟨cons true (cons false (cons false (cons false (L)))), cons false (cons true (cons true (cons true (cons false (R))))), .C⟩ = some ⟨cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (L)))))))), cons false (R), .C⟩ := by
  have h0 : steps 12 ⟨cons true (cons false (cons false (cons false (L)))), cons false (cons true (cons true (cons true (cons false (R))))), .C⟩ = some ⟨cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (L)))))))), cons false (R), .C⟩ := rfl
  exact steps_congr trans (a := 12) (by omega) (h0)

/-- phase C after 0001, a run of 4 ones -/
theorem cross_C0001_4 (L R : Tape) :
    steps (13) ⟨cons true (cons false (cons false (cons false (L)))), cons false (cons true (cons true (cons true (cons true (cons false (R)))))), .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (L))))))))), cons false (R), .E⟩ := by
  have h0 : steps 13 ⟨cons true (cons false (cons false (cons false (L)))), cons false (cons true (cons true (cons true (cons true (cons false (R)))))), .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (L))))))))), cons false (R), .E⟩ := rfl
  exact steps_congr trans (a := 13) (by omega) (h0)

/-- phase C after 1001, a run of 2 ones -/
theorem cross_C1001_2 (L R : Tape) :
    steps (9) ⟨cons true (cons false (cons false (cons true (L)))), cons false (cons true (cons true (cons false (R)))), .C⟩ = some ⟨cons false (cons false (cons true (cons true (cons true (cons false (cons true (L))))))), cons false (R), .E⟩ := by
  have h0 : steps 9 ⟨cons true (cons false (cons false (cons true (L)))), cons false (cons true (cons true (cons false (R)))), .C⟩ = some ⟨cons false (cons false (cons true (cons true (cons true (cons false (cons true (L))))))), cons false (R), .E⟩ := rfl
  exact steps_congr trans (a := 9) (by omega) (h0)

/-- phase C after 1001, a run of 3 ones -/
theorem cross_C1001_3 (L R : Tape) :
    steps (12) ⟨cons true (cons false (cons false (cons true (L)))), cons false (cons true (cons true (cons true (cons false (R))))), .C⟩ = some ⟨cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (L)))))))), cons false (R), .C⟩ := by
  have h0 : steps 12 ⟨cons true (cons false (cons false (cons true (L)))), cons false (cons true (cons true (cons true (cons false (R))))), .C⟩ = some ⟨cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (L)))))))), cons false (R), .C⟩ := rfl
  exact steps_congr trans (a := 12) (by omega) (h0)

/-- phase C after 1001, a run of 4 ones -/
theorem cross_C1001_4 (L R : Tape) :
    steps (13) ⟨cons true (cons false (cons false (cons true (L)))), cons false (cons true (cons true (cons true (cons true (cons false (R)))))), .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (L))))))))), cons false (R), .E⟩ := by
  have h0 : steps 13 ⟨cons true (cons false (cons false (cons true (L)))), cons false (cons true (cons true (cons true (cons true (cons false (R)))))), .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (L))))))))), cons false (R), .E⟩ := rfl
  exact steps_congr trans (a := 13) (by omega) (h0)

/-- phase C after 01000110, a run of 1 ones -/
theorem cross_C01000110_1 (L R : Tape) :
    steps (22) ⟨cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (L)))))))), cons false (cons true (cons false (R))), .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))), cons false (R), .E⟩ := by
  have h0 : steps 22 ⟨cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (L)))))))), cons false (cons true (cons false (R))), .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (L)))))))))), cons false (R), .E⟩ := rfl
  exact steps_congr trans (a := 22) (by omega) (h0)

/-- phase C after 11000110, a run of 1 ones -/
theorem cross_C11000110_1 (L R : Tape) :
    steps (22) ⟨cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons true (L)))))))), cons false (cons true (cons false (R))), .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (L)))))))))), cons false (R), .E⟩ := by
  have h0 : steps 22 ⟨cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons true (L)))))))), cons false (cons true (cons false (R))), .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (L)))))))))), cons false (R), .E⟩ := rfl
  exact steps_congr trans (a := 22) (by omega) (h0)

/-- phase E after 0010, a run of 1 ones -/
theorem cross_E0010_1 (L R : Tape) :
    steps (2) ⟨cons false (cons true (cons false (cons false (L)))), cons false (cons true (cons false (R))), .E⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (cons false (L)))))), cons false (R), .C⟩ := by
  have h0 : steps 2 ⟨cons false (cons true (cons false (cons false (L)))), cons false (cons true (cons false (R))), .E⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (cons false (L)))))), cons false (R), .C⟩ := rfl
  exact steps_congr trans (a := 2) (by omega) (h0)

/-- phase E after 0100, a run of 2 ones -/
theorem cross_E0100_2 (L R : Tape) :
    steps (3) ⟨cons false (cons false (cons true (cons false (L)))), cons false (cons true (cons true (cons false (R)))), .E⟩ = some ⟨cons false (cons true (cons false (cons false (cons false (cons true (cons false (L))))))), cons false (R), .E⟩ := by
  have h0 : steps 3 ⟨cons false (cons false (cons true (cons false (L)))), cons false (cons true (cons true (cons false (R)))), .E⟩ = some ⟨cons false (cons true (cons false (cons false (cons false (cons true (cons false (L))))))), cons false (R), .E⟩ := rfl
  exact steps_congr trans (a := 3) (by omega) (h0)

/-- phase E after 0100, a run of 3 ones -/
theorem cross_E0100_3 (L R : Tape) :
    steps (6) ⟨cons false (cons false (cons true (cons false (L)))), cons false (cons true (cons true (cons true (cons false (R))))), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (L)))))))), cons false (R), .C⟩ := by
  have h0 : steps 6 ⟨cons false (cons false (cons true (cons false (L)))), cons false (cons true (cons true (cons true (cons false (R))))), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (L)))))))), cons false (R), .C⟩ := rfl
  exact steps_congr trans (a := 6) (by omega) (h0)

/-- phase E after 0100, a run of 4 ones -/
theorem cross_E0100_4 (L R : Tape) :
    steps (7) ⟨cons false (cons false (cons true (cons false (L)))), cons false (cons true (cons true (cons true (cons true (cons false (R)))))), .E⟩ = some ⟨cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (L))))))))), cons false (R), .E⟩ := by
  have h0 : steps 7 ⟨cons false (cons false (cons true (cons false (L)))), cons false (cons true (cons true (cons true (cons true (cons false (R)))))), .E⟩ = some ⟨cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (L))))))))), cons false (R), .E⟩ := rfl
  exact steps_congr trans (a := 7) (by omega) (h0)

/-- phase E after 1100, a run of 1 ones -/
theorem cross_E1100_1 (L R : Tape) :
    steps (2) ⟨cons false (cons false (cons true (cons true (L)))), cons false (cons true (cons false (R))), .E⟩ = some ⟨cons true (cons false (cons false (cons false (cons true (cons true (L)))))), cons false (R), .C⟩ := by
  have h0 : steps 2 ⟨cons false (cons false (cons true (cons true (L)))), cons false (cons true (cons false (R))), .E⟩ = some ⟨cons true (cons false (cons false (cons false (cons true (cons true (L)))))), cons false (R), .C⟩ := rfl
  exact steps_congr trans (a := 2) (by omega) (h0)

/-- phase E after 1100, a run of 2 ones -/
theorem cross_E1100_2 (L R : Tape) :
    steps (3) ⟨cons false (cons false (cons true (cons true (L)))), cons false (cons true (cons true (cons false (R)))), .E⟩ = some ⟨cons false (cons true (cons false (cons false (cons false (cons true (cons true (L))))))), cons false (R), .E⟩ := by
  have h0 : steps 3 ⟨cons false (cons false (cons true (cons true (L)))), cons false (cons true (cons true (cons false (R)))), .E⟩ = some ⟨cons false (cons true (cons false (cons false (cons false (cons true (cons true (L))))))), cons false (R), .E⟩ := rfl
  exact steps_congr trans (a := 3) (by omega) (h0)

/-- phase E after 1100, a run of 3 ones -/
theorem cross_E1100_3 (L R : Tape) :
    steps (6) ⟨cons false (cons false (cons true (cons true (L)))), cons false (cons true (cons true (cons true (cons false (R))))), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons true (L)))))))), cons false (R), .C⟩ := by
  have h0 : steps 6 ⟨cons false (cons false (cons true (cons true (L)))), cons false (cons true (cons true (cons true (cons false (R))))), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons true (L)))))))), cons false (R), .C⟩ := rfl
  exact steps_congr trans (a := 6) (by omega) (h0)

/-- phase E after 1100, a run of 4 ones -/
theorem cross_E1100_4 (L R : Tape) :
    steps (7) ⟨cons false (cons false (cons true (cons true (L)))), cons false (cons true (cons true (cons true (cons true (cons false (R)))))), .E⟩ = some ⟨cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons true (L))))))))), cons false (R), .E⟩ := by
  have h0 : steps 7 ⟨cons false (cons false (cons true (cons true (L)))), cons false (cons true (cons true (cons true (cons true (cons false (R)))))), .E⟩ = some ⟨cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons true (L))))))))), cons false (R), .E⟩ := rfl
  exact steps_congr trans (a := 7) (by omega) (h0)

/-- phase C after 0010111 (00111)^j 010, a run of one 1: a carry back over the j words -/
theorem cross_carry (j : Nat) (L R : Tape) :
    steps (18 * j + 40) ⟨cons false (cons true (cons false (rep (j) [true, true, true, false, false] (cons true (cons true (cons true (cons false (cons true (cons false (cons false (L))))))))))), cons false (cons true (cons false (R))), .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons true (cons true (cons true (rep (j) [false, false, true, true, true] (cons false (cons false (cons true (cons true (cons true (L))))))))))))), cons false (R), .E⟩ := by
  have h0 : steps 4 ⟨cons false (cons true (cons false (rep (j) [true, true, true, false, false] (cons true (cons true (cons true (cons false (cons true (cons false (cons false (L))))))))))), cons false (cons true (cons false (R))), .C⟩ = some ⟨cons false (rep (j) [true, true, true, false, false] (cons true (cons true (cons true (cons false (cons true (cons false (cons false (L))))))))), cons false (cons true (cons true (cons true (cons false (R))))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (j) [true, true, true, false, false] (cons true (cons true (cons true (cons false (cons true (cons false (cons false (L))))))))), cons false (cons true (cons true (cons true (cons false (R))))), .D⟩ = some ⟨rep (j) [false, true, true, true, false] (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons false (L))))))))), cons false (cons true (cons true (cons true (cons false (R))))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (j) [true, true, true, false, false] (cons true (cons true (cons true (cons false (cons true (cons false (cons false (L))))))))) = rep (j) [false, true, true, true, false] (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons false (L))))))))) from
      rep_rotate (j) [false] [true, true, true, false, false] [false, true, true, true, false] rfl (cons true (cons true (cons true (cons false (cons true (cons false (cons false (L))))))))]
  have c2 : ∀ L R : Tape, steps 7 ⟨app [false, true, true, true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [true, false, true, false, true] R), .D⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 7) ⟨rep n [false, true, true, true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [true, false, true, false, true] R)), .D⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((j) * 7) ⟨rep (j) [false, true, true, true, false] (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons false (L))))))))), cons false (cons true (cons true (cons true (cons false (R))))), .D⟩ = some ⟨cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons false (L)))))))), cons false (rep (j) [true, false, true, false, true] (cons true (cons true (cons true (cons false (R)))))), .D⟩ :=
    g2 (j) (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons false (L))))))))) (cons true (cons true (cons true (cons false (R)))))
  have h3 : steps 22 ⟨cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons false (L)))))))), cons false (rep (j) [true, false, true, false, true] (cons true (cons true (cons true (cons false (R)))))), .D⟩ = some ⟨cons false (cons false (cons false (cons true (cons true (cons true (L)))))), cons true (cons false (cons true (rep (j) [true, false, true, false, true] (cons true (cons true (cons true (cons false (R)))))))), .F⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons false (cons false (cons true (cons true (cons true (L)))))), cons true (cons false (cons true (rep (j) [true, false, true, false, true] (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons false (cons false (cons false (cons true (cons true (cons true (L)))))), rep (j) [true, false, true, true, false] (cons true (cons false (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ := by
    simp only [steps_zero, show cons true (cons false (cons true (rep (j) [true, false, true, false, true] (cons true (cons true (cons true (cons false (R)))))))) = rep (j) [true, false, true, true, false] (cons true (cons false (cons true (cons true (cons true (cons true (cons false (R)))))))) from
      rep_rotate (j) [true, false, true] [true, false, true, false, true] [true, false, true, true, false] rfl (cons true (cons true (cons true (cons false (R)))))]
  have c5 : ∀ L R : Tape, steps 11 ⟨app [false] L, app [true, false, true, true, false] R, .F⟩ = some ⟨app [false] (app [false, false, true, true, true] L), R, .F⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 11) ⟨(cons false (L)), rep n [true, false, true, true, false] R, .F⟩ = some ⟨(cons false (rep n [false, false, true, true, true] L)), R, .F⟩ := fun n => cross_r trans c5 n
  have h5 : steps ((j) * 11) ⟨cons false (cons false (cons false (cons true (cons true (cons true (L)))))), rep (j) [true, false, true, true, false] (cons true (cons false (cons true (cons true (cons true (cons true (cons false (R)))))))), .F⟩ = some ⟨cons false (rep (j) [false, false, true, true, true] (cons false (cons false (cons true (cons true (cons true (L))))))), cons true (cons false (cons true (cons true (cons true (cons true (cons false (R))))))), .F⟩ :=
    g5 (j) (cons false (cons false (cons true (cons true (cons true (L)))))) (cons true (cons false (cons true (cons true (cons true (cons true (cons false (R))))))))
  have h6 : steps 14 ⟨cons false (rep (j) [false, false, true, true, true] (cons false (cons false (cons true (cons true (cons true (L))))))), cons true (cons false (cons true (cons true (cons true (cons true (cons false (R))))))), .F⟩ = some ⟨cons false (cons false (cons true (cons false (cons true (cons true (cons true (rep (j) [false, false, true, true, true] (cons false (cons false (cons true (cons true (cons true (L))))))))))))), cons false (R), .E⟩ := rfl
  exact steps_congr trans (a := 4 + (0 + ((j) * 7 + (22 + (0 + ((j) * 11 + (14))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- the trip back over the word of 0101 -/
theorem back_0101 (L R : Tape) :
    steps (8) ⟨cons true (cons false (cons true (cons true (L)))), cons false (R), .D⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons true (R))))), .D⟩ := by
  have h0 : steps 8 ⟨cons true (cons false (cons true (cons true (L)))), cons false (R), .D⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons true (R))))), .D⟩ := rfl
  exact steps_congr trans (a := 8) (by omega) (h0)

/-- the trip back over the word of 11 -/
theorem back_11 (L R : Tape) :
    steps (2) ⟨cons true (cons false (L)), cons true (R), .D⟩ = some ⟨L, cons false (cons true (cons false (R))), .D⟩ := by
  have h0 : steps 2 ⟨cons true (cons false (L)), cons true (R), .D⟩ = some ⟨L, cons false (cons true (cons false (R))), .D⟩ := rfl
  exact steps_congr trans (a := 2) (by omega) (h0)

/-- the trip back over the word of 01100 -/
theorem back_01100 (L R : Tape) :
    steps (31) ⟨cons true (cons true (cons false (cons false (cons false (L))))), cons false (cons true (cons false (R))), .D⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (R)))))))), .D⟩ := by
  have h0 : steps 30 ⟨cons true (cons true (cons false (cons false (cons false (L))))), cons false (cons true (cons false (R))), .D⟩ = some ⟨cons false (L), cons true (cons false (cons true (cons false (cons true (cons true (cons true (R))))))), .A⟩ := rfl
  have h1 : steps 1 ⟨cons false (L), cons true (cons false (cons true (cons false (cons true (cons true (cons true (R))))))), .A⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (R)))))))), .D⟩ := rfl
  exact steps_congr trans (a := 30 + (1)) (by omega) (steps_seq trans h0 (h1))

/-- the trip back over the word of 001 -/
theorem back_001 (L R : Tape) :
    steps (5) ⟨cons false (cons true (cons true (L))), cons false (R), .D⟩ = some ⟨L, cons true (cons true (cons false (cons true (R)))), .D⟩ := by
  have h0 : steps 5 ⟨cons false (cons true (cons true (L))), cons false (R), .D⟩ = some ⟨L, cons true (cons true (cons false (cons true (R)))), .D⟩ := rfl
  exact steps_congr trans (a := 5) (by omega) (h0)

/-- the trip back over the word of 0100 -/
theorem back_0100 (j : Nat) (L R : Tape) :
    steps (18 * j + 46) ⟨cons true (cons false (cons false (cons false (L)))), cons false (rep (j) [true, false, true, false, true] (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (R)))))))))), .D⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (rep (j) [true, false, true, false, true] (cons true (cons false (cons true (cons false (cons true (cons true (cons true (R)))))))))))))), .D⟩ := by
  have h0 : steps 5 ⟨cons true (cons false (cons false (cons false (L)))), cons false (rep (j) [true, false, true, false, true] (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (R)))))))))), .D⟩ = some ⟨cons true (cons false (cons false (L))), cons false (cons true (rep (j) [true, false, true, false, true] (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (R))))))))))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons false (cons false (L))), cons false (cons true (rep (j) [true, false, true, false, true] (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (R))))))))))), .C⟩ = some ⟨cons true (cons false (cons false (L))), rep (j) [false, true, true, false, true] (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (R))))))))))), .C⟩ := by
    simp only [steps_zero, show cons false (cons true (rep (j) [true, false, true, false, true] (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (R))))))))))) = rep (j) [false, true, true, false, true] (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (R))))))))))) from
      rep_rotate (j) [false, true] [true, false, true, false, true] [false, true, true, false, true] rfl (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (R)))))))))]
  have c2 : ∀ L R : Tape, steps 11 ⟨app [true, false] L, app [false, true, true, false, true] R, .C⟩ = some ⟨app [true, false] (app [false, false, true, true, true] L), R, .C⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 11) ⟨(cons true (cons false (L))), rep n [false, true, true, false, true] R, .C⟩ = some ⟨(cons true (cons false (rep n [false, false, true, true, true] L))), R, .C⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((j) * 11) ⟨cons true (cons false (cons false (L))), rep (j) [false, true, true, false, true] (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (R))))))))))), .C⟩ = some ⟨cons true (cons false (rep (j) [false, false, true, true, true] (cons false (L)))), cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (R)))))))))), .C⟩ :=
    g2 (j) (cons false (L)) (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (R)))))))))))
  have h3 : steps 30 ⟨cons true (cons false (rep (j) [false, false, true, true, true] (cons false (L)))), cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (R)))))))))), .C⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (rep (j) [false, false, true, true, true] (cons false (L)))))))))), cons true (cons true (cons true (cons true (R)))), .D⟩ := rfl
  have h4 : steps 5 ⟨cons true (cons true (cons true (cons false (cons false (cons true (cons true (cons true (rep (j) [false, false, true, true, true] (cons false (L)))))))))), cons true (cons true (cons true (cons true (R)))), .D⟩ = some ⟨cons true (cons true (cons true (rep (j) [false, false, true, true, true] (cons false (L))))), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (R))))))))), .B⟩ := rfl
  have h5 : steps 0 ⟨cons true (cons true (cons true (rep (j) [false, false, true, true, true] (cons false (L))))), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (R))))))))), .B⟩ = some ⟨rep (j) [true, true, true, false, false] (cons true (cons true (cons true (cons false (L))))), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (R))))))))), .B⟩ := by
    simp only [steps_zero, show cons true (cons true (cons true (rep (j) [false, false, true, true, true] (cons false (L))))) = rep (j) [true, true, true, false, false] (cons true (cons true (cons true (cons false (L))))) from
      rep_rotate (j) [true, true, true] [false, false, true, true, true] [true, true, true, false, false] rfl (cons false (L))]
  have c6 : ∀ L R : Tape, steps 7 ⟨app [true, true, true, false, false] L, app [false, false] R, .B⟩ = some ⟨L, app [false, false] (app [true, false, true, false, true] R), .B⟩ := fun _ _ => rfl
  have g6 : ∀ (n : Nat) (L R : Tape), steps (n * 7) ⟨rep n [true, true, true, false, false] L, (cons false (cons false (R))), .B⟩ = some ⟨L, (cons false (cons false (rep n [true, false, true, false, true] R))), .B⟩ := fun n => cross_l trans c6 n
  have h6 : steps ((j) * 7) ⟨rep (j) [true, true, true, false, false] (cons true (cons true (cons true (cons false (L))))), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (R))))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons false (cons false (rep (j) [true, false, true, false, true] (cons true (cons false (cons true (cons false (cons true (cons true (cons true (R)))))))))), .B⟩ :=
    g6 (j) (cons true (cons true (cons true (cons false (L))))) (cons true (cons false (cons true (cons false (cons true (cons true (cons true (R))))))))
  have h7 : steps 6 ⟨cons true (cons true (cons true (cons false (L)))), cons false (cons false (rep (j) [true, false, true, false, true] (cons true (cons false (cons true (cons false (cons true (cons true (cons true (R)))))))))), .B⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (rep (j) [true, false, true, false, true] (cons true (cons false (cons true (cons false (cons true (cons true (cons true (R)))))))))))))), .D⟩ := rfl
  exact steps_congr trans (a := 5 + (0 + ((j) * 11 + (30 + (5 + (0 + ((j) * 7 + (6)))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (steps_seq trans h6 (h7))))))))

end H106785
