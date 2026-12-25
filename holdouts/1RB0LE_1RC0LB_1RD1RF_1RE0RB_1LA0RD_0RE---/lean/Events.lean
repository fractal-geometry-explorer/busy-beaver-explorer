import Machine

/-! The turns at the rare defects of 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---, written by `py/gen_events.py` (bbtools.symtm.prove). -/

namespace H3006

open TM

/-- The turn at `S <0> 0`, first right block at least 2. -/
theorem turn_S0_0 (y : Nat) (L R : Tape) :
    steps (2 * y + 18) ⟨cons false (cons false (cons false (cons true (cons true (cons false (L)))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L))))))))))))), R, .D⟩ := by
  have h0 : steps 17 ⟨cons false (cons false (cons false (cons true (cons true (cons false (L)))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L))))))))))), rep (y) [true, false] (cons true (R)), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, false] R, .E⟩ = some ⟨(rep n [true, false] L), R, .E⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((y) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L))))))))))), rep (y) [true, false] (cons true (R)), .E⟩ = some ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L)))))))))))), cons true (R), .E⟩ :=
    g1 (y) (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L)))))))))))) (cons true (R))
  have h2 : steps 1 ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L)))))))))))), cons true (R), .E⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L))))))))))))), R, .D⟩ := rfl
  exact steps_congr trans (a := 17 + ((y) * 2 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The turn at `S <1> 0`, first right block at least 2. -/
theorem turn_S1_0 (y : Nat) (L R : Tape) :
    steps (2 * y + 20) ⟨cons false (cons false (cons true (cons false (cons false (cons true (cons true (cons false (L)))))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (rep (y + 2) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L))))))))))), R, .D⟩ := by
  have h0 : steps 14 ⟨cons false (cons false (cons true (cons false (cons false (cons true (cons true (cons false (L)))))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))), cons false (rep (y + 2) [true, false] (cons true (R))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))), cons false (rep (y + 2) [true, false] (cons true (R))), .D⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))), rep (y + 2) [false, true] (cons false (cons true (R))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (y + 2) [true, false] (cons true (R))) = rep (y + 2) [false, true] (cons false (cons true (R))) from
      rep_rotate (y + 2) [false] [true, false] [false, true] rfl (cons true (R))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .D⟩ = some ⟨(rep n [false, true] L), R, .D⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((y + 2) * 2) ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))), rep (y + 2) [false, true] (cons false (cons true (R))), .D⟩ = some ⟨rep (y + 2) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L))))))))), cons false (cons true (R)), .D⟩ :=
    g2 (y + 2) (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L))))))))) (cons false (cons true (R)))
  have h3 : steps 2 ⟨rep (y + 2) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L))))))))), cons false (cons true (R)), .D⟩ = some ⟨cons false (cons true (rep (y + 2) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L))))))))))), R, .D⟩ := rfl
  exact steps_congr trans (a := 14 + (0 + ((y + 2) * 2 + (2)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- The turn at `0 <0> 1 <0> 1`, first right block at least 2. -/
theorem turn_frozen (y : Nat) (L R : Tape) :
    steps (2 * y + 8) ⟨cons true (cons true (cons false (L))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (rep (y + 2) [false, true] (cons false (cons true (cons false (L)))))), R, .D⟩ := by
  have h0 : steps 2 ⟨cons true (cons true (cons false (L))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (cons false (L))), cons false (rep (y + 2) [true, false] (cons true (R))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (cons false (L))), cons false (rep (y + 2) [true, false] (cons true (R))), .D⟩ = some ⟨cons false (cons true (cons false (L))), rep (y + 2) [false, true] (cons false (cons true (R))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (y + 2) [true, false] (cons true (R))) = rep (y + 2) [false, true] (cons false (cons true (R))) from
      rep_rotate (y + 2) [false] [true, false] [false, true] rfl (cons true (R))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .D⟩ = some ⟨(rep n [false, true] L), R, .D⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((y + 2) * 2) ⟨cons false (cons true (cons false (L))), rep (y + 2) [false, true] (cons false (cons true (R))), .D⟩ = some ⟨rep (y + 2) [false, true] (cons false (cons true (cons false (L)))), cons false (cons true (R)), .D⟩ :=
    g2 (y + 2) (cons false (cons true (cons false (L)))) (cons false (cons true (R)))
  have h3 : steps 2 ⟨rep (y + 2) [false, true] (cons false (cons true (cons false (L)))), cons false (cons true (R)), .D⟩ = some ⟨cons false (cons true (rep (y + 2) [false, true] (cons false (cons true (cons false (L)))))), R, .D⟩ := rfl
  exact steps_congr trans (a := 2 + (0 + ((y + 2) * 2 + (2)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- The turn at `<a+1> 0 <0> 0`, first right block at least 2. -/
theorem turn_a00 (a y : Nat) (L R : Tape) :
    steps (2 * y + 18) ⟨cons false (cons false (rep (a + 1) [false, true] (L))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (rep (a) [false, true] (L)))))))))))), R, .D⟩ := by
  have h0 : steps 17 ⟨cons false (cons false (rep (a + 1) [false, true] (L))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (rep (a) [false, true] (L)))))))))), rep (y) [true, false] (cons true (R)), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, false] R, .E⟩ = some ⟨(rep n [true, false] L), R, .E⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((y) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (rep (a) [false, true] (L)))))))))), rep (y) [true, false] (cons true (R)), .E⟩ = some ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (rep (a) [false, true] (L))))))))))), cons true (R), .E⟩ :=
    g1 (y) (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (rep (a) [false, true] (L))))))))))) (cons true (R))
  have h2 : steps 1 ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (rep (a) [false, true] (L))))))))))), cons true (R), .E⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (rep (a) [false, true] (L)))))))))))), R, .D⟩ := rfl
  exact steps_congr trans (a := 17 + ((y) * 2 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The turn at `S <0> 0 <0> 0`, first right block at least 2. -/
theorem turn_S000 (y : Nat) (L R : Tape) :
    steps (2 * y + 18) ⟨cons false (cons false (cons false (cons false (cons true (cons true (cons false (L))))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))))))))), R, .D⟩ := by
  have h0 : steps 17 ⟨cons false (cons false (cons false (cons false (cons true (cons true (cons false (L))))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))))))), rep (y) [true, false] (cons true (R)), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, false] R, .E⟩ = some ⟨(rep n [true, false] L), R, .E⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((y) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))))))), rep (y) [true, false] (cons true (R)), .E⟩ = some ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L))))))))))))), cons true (R), .E⟩ :=
    g1 (y) (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L))))))))))))) (cons true (R))
  have h2 : steps 1 ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L))))))))))))), cons true (R), .E⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))))))))), R, .D⟩ := rfl
  exact steps_congr trans (a := 17 + ((y) * 2 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The turn at `<a> 0 <1> 0`, first right block at least 2. -/
theorem turn_a010 (a y : Nat) (L R : Tape) :
    steps (2 * y + 20) ⟨cons false (cons false (cons true (cons false (rep (a) [false, true] (L))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (rep (y + 2) [false, true] (cons false (cons true (cons false (cons true (rep (a) [false, true] (L)))))))), R, .D⟩ := by
  have h0 : steps 14 ⟨cons false (cons false (cons true (cons false (rep (a) [false, true] (L))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (rep (a) [false, true] (L))))), cons false (rep (y + 2) [true, false] (cons true (R))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (cons false (cons true (rep (a) [false, true] (L))))), cons false (rep (y + 2) [true, false] (cons true (R))), .D⟩ = some ⟨cons false (cons true (cons false (cons true (rep (a) [false, true] (L))))), rep (y + 2) [false, true] (cons false (cons true (R))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (y + 2) [true, false] (cons true (R))) = rep (y + 2) [false, true] (cons false (cons true (R))) from
      rep_rotate (y + 2) [false] [true, false] [false, true] rfl (cons true (R))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .D⟩ = some ⟨(rep n [false, true] L), R, .D⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((y + 2) * 2) ⟨cons false (cons true (cons false (cons true (rep (a) [false, true] (L))))), rep (y + 2) [false, true] (cons false (cons true (R))), .D⟩ = some ⟨rep (y + 2) [false, true] (cons false (cons true (cons false (cons true (rep (a) [false, true] (L)))))), cons false (cons true (R)), .D⟩ :=
    g2 (y + 2) (cons false (cons true (cons false (cons true (rep (a) [false, true] (L)))))) (cons false (cons true (R)))
  have h3 : steps 2 ⟨rep (y + 2) [false, true] (cons false (cons true (cons false (cons true (rep (a) [false, true] (L)))))), cons false (cons true (R)), .D⟩ = some ⟨cons false (cons true (rep (y + 2) [false, true] (cons false (cons true (cons false (cons true (rep (a) [false, true] (L)))))))), R, .D⟩ := rfl
  exact steps_congr trans (a := 14 + (0 + ((y + 2) * 2 + (2)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- The turn at `<x+2> 1 <1> 0`, first right block at least 2. -/
theorem turn_x110 (x y : Nat) (L R : Tape) :
    steps (2 * y + 34) ⟨cons false (cons false (cons true (cons true (rep (x + 2) [false, true] (L))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (x + 1) [false, true] (L)))))))))))))), R, .D⟩ := by
  have h0 : steps 33 ⟨cons false (cons false (cons true (cons true (rep (x + 2) [false, true] (L))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (x + 1) [false, true] (L)))))))))))), rep (y) [true, false] (cons true (R)), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, false] R, .E⟩ = some ⟨(rep n [true, false] L), R, .E⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((y) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (x + 1) [false, true] (L)))))))))))), rep (y) [true, false] (cons true (R)), .E⟩ = some ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (x + 1) [false, true] (L))))))))))))), cons true (R), .E⟩ :=
    g1 (y) (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (x + 1) [false, true] (L))))))))))))) (cons true (R))
  have h2 : steps 1 ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (x + 1) [false, true] (L))))))))))))), cons true (R), .E⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (x + 1) [false, true] (L)))))))))))))), R, .D⟩ := rfl
  exact steps_congr trans (a := 33 + ((y) * 2 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The turn at `S 1 <1> 0`, first right block at least 2. -/
theorem turn_S110 (y : Nat) (L R : Tape) :
    steps (2 * y + 38) ⟨cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (cons false (L))))))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L)))))))))))))))), R, .D⟩ := by
  have h0 : steps 37 ⟨cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (cons false (L))))))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L)))))))))))))), rep (y) [true, false] (cons true (R)), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, false] R, .E⟩ = some ⟨(rep n [true, false] L), R, .E⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((y) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L)))))))))))))), rep (y) [true, false] (cons true (R)), .E⟩ = some ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L))))))))))))))), cons true (R), .E⟩ :=
    g1 (y) (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L))))))))))))))) (cons true (R))
  have h2 : steps 1 ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L))))))))))))))), cons true (R), .E⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L)))))))))))))))), R, .D⟩ := rfl
  exact steps_congr trans (a := 37 + ((y) * 2 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The turn at `S <1> 1 <1> 0`, first right block at least 2. -/
theorem turn_S1110 (y : Nat) (L R : Tape) :
    steps (2 * y + 34) ⟨cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (L))))))))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (L)))))))))))))))))), R, .D⟩ := by
  have h0 : steps 33 ⟨cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (L))))))))))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (L)))))))))))))))), rep (y) [true, false] (cons true (R)), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, false] R, .E⟩ = some ⟨(rep n [true, false] L), R, .E⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((y) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (L)))))))))))))))), rep (y) [true, false] (cons true (R)), .E⟩ = some ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (L))))))))))))))))), cons true (R), .E⟩ :=
    g1 (y) (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (L))))))))))))))))) (cons true (R))
  have h2 : steps 1 ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (L))))))))))))))))), cons true (R), .E⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (L)))))))))))))))))), R, .D⟩ := rfl
  exact steps_congr trans (a := 33 + ((y) * 2 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The turn at `0 <0> 1 <0> 1 <0> 1`, first right block at least 2. -/
theorem turn_frozen3 (y : Nat) (L R : Tape) :
    steps (2 * y + 8) ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (rep (y + 2) [false, true] (cons false (cons true (cons true (cons false (L))))))), R, .D⟩ := by
  have h0 : steps 2 ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (cons true (cons false (L)))), cons false (rep (y + 2) [true, false] (cons true (R))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (cons true (cons false (L)))), cons false (rep (y + 2) [true, false] (cons true (R))), .D⟩ = some ⟨cons false (cons true (cons true (cons false (L)))), rep (y + 2) [false, true] (cons false (cons true (R))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (y + 2) [true, false] (cons true (R))) = rep (y + 2) [false, true] (cons false (cons true (R))) from
      rep_rotate (y + 2) [false] [true, false] [false, true] rfl (cons true (R))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .D⟩ = some ⟨(rep n [false, true] L), R, .D⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((y + 2) * 2) ⟨cons false (cons true (cons true (cons false (L)))), rep (y + 2) [false, true] (cons false (cons true (R))), .D⟩ = some ⟨rep (y + 2) [false, true] (cons false (cons true (cons true (cons false (L))))), cons false (cons true (R)), .D⟩ :=
    g2 (y + 2) (cons false (cons true (cons true (cons false (L))))) (cons false (cons true (R)))
  have h3 : steps 2 ⟨rep (y + 2) [false, true] (cons false (cons true (cons true (cons false (L))))), cons false (cons true (R)), .D⟩ = some ⟨cons false (cons true (rep (y + 2) [false, true] (cons false (cons true (cons true (cons false (L))))))), R, .D⟩ := rfl
  exact steps_congr trans (a := 2 + (0 + ((y + 2) * 2 + (2)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- The left end of the tape, with no defect at all: `<2> S` is put in front. -/
theorem turn_edge (y : Nat) (R : Tape) :
    steps (2 * y + 18) ⟨blank, cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (blank)))))))))), R, .D⟩ := by
  have h0 : steps 17 ⟨blank, cons true (rep (y + 2) [true, false] (cons true (R))), .A⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (blank)))))))), rep (y) [true, false] (cons true (R)), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, false] R, .E⟩ = some ⟨(rep n [true, false] L), R, .E⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((y) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (blank)))))))), rep (y) [true, false] (cons true (R)), .E⟩ = some ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (blank))))))))), cons true (R), .E⟩ :=
    g1 (y) (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (blank))))))))) (cons true (R))
  have h2 : steps 1 ⟨rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (blank))))))))), cons true (R), .E⟩ = some ⟨cons false (rep (y) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (blank)))))))))), R, .D⟩ := rfl
  exact steps_congr trans (a := 17 + ((y) * 2 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The turn at `S <0> 0` in a zone of one block `<0>`, up to the blank end. -/
theorem short0_S0_0 (L : Tape) :
    steps (16) ⟨cons false (cons false (cons false (cons true (cons true (cons false (L)))))), cons true (cons true (blank)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L)))))))))), blank, .D⟩ := by
  have h0 : steps 16 ⟨cons false (cons false (cons false (cons true (cons true (cons false (L)))))), cons true (cons true (blank)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L)))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 16) (by omega) (h0)

/-- The turn at `S <0> 0` in a zone of one block `<1>`, up to the blank end. -/
theorem short1_S0_0 (L : Tape) :
    steps (53) ⟨cons false (cons false (cons false (cons true (cons true (cons false (L)))))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (L))))))))))))), blank, .D⟩ := by
  have h0 : steps 40 ⟨cons false (cons false (cons false (cons true (cons true (cons false (L)))))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))))), .E⟩ := rfl
  have h1 : steps 13 ⟨cons true (cons true (cons true (cons false (L)))), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))))), .E⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (L))))))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 40 + (13)) (by omega) (steps_seq trans h0 (h1))

/-- The turn at `S <1> 0` in a zone of one block `<0>`, up to the blank end. -/
theorem short0_S1_0 (L : Tape) :
    steps (16) ⟨cons false (cons false (cons true (cons false (cons false (cons true (cons true (cons false (L)))))))), cons true (cons true (blank)), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))))), blank, .D⟩ := by
  have h0 : steps 16 ⟨cons false (cons false (cons true (cons false (cons false (cons true (cons true (cons false (L)))))))), cons true (cons true (blank)), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 16) (by omega) (h0)

/-- The turn at `S <1> 0` in a zone of one block `<1>`, up to the blank end. -/
theorem short1_S1_0 (L : Tape) :
    steps (18) ⟨cons false (cons false (cons true (cons false (cons false (cons true (cons true (cons false (L)))))))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))))))), blank, .D⟩ := by
  have h0 : steps 18 ⟨cons false (cons false (cons true (cons false (cons false (cons true (cons true (cons false (L)))))))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 18) (by omega) (h0)

/-- The turn at `0 <0> 1 <0> 1` in a zone of one block `<0>`, up to the blank end. -/
theorem short0_frozen (L : Tape) :
    steps (4) ⟨cons true (cons true (cons false (L))), cons true (cons true (blank)), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (L))))), blank, .D⟩ := by
  have h0 : steps 4 ⟨cons true (cons true (cons false (L))), cons true (cons true (blank)), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (L))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 4) (by omega) (h0)

/-- The turn at `0 <0> 1 <0> 1` in a zone of one block `<1>`, up to the blank end. -/
theorem short1_frozen (L : Tape) :
    steps (6) ⟨cons true (cons true (cons false (L))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (L))))))), blank, .D⟩ := by
  have h0 : steps 6 ⟨cons true (cons true (cons false (L))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (L))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 6) (by omega) (h0)

/-- The turn at `<a+1> 0 <0> 0` in a zone of one block `<0>`, up to the blank end. -/
theorem short0_a00 (a : Nat) (L : Tape) :
    steps (16) ⟨cons false (cons false (rep (a + 1) [false, true] (L))), cons true (cons true (blank)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (rep (a) [false, true] (L))))))))), blank, .D⟩ := by
  have h0 : steps 16 ⟨cons false (cons false (rep (a + 1) [false, true] (L))), cons true (cons true (blank)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (rep (a) [false, true] (L))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 16) (by omega) (h0)

/-- The turn at `<a+1> 0 <0> 0` in a zone of one block `<1>`, up to the blank end. -/
theorem short1_a00 (a : Nat) (L : Tape) :
    steps (53) ⟨cons false (cons false (rep (a + 1) [false, true] (L))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (a) [false, true] (L)))))))))))), blank, .D⟩ := by
  have h0 : steps 40 ⟨cons false (cons false (rep (a + 1) [false, true] (L))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons true (cons true (rep (a) [false, true] (L))), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))))), .E⟩ := rfl
  have h1 : steps 13 ⟨cons true (cons true (rep (a) [false, true] (L))), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))))), .E⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (a) [false, true] (L)))))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 40 + (13)) (by omega) (steps_seq trans h0 (h1))

/-- The turn at `S <0> 0 <0> 0` in a zone of one block `<0>`, up to the blank end. -/
theorem short0_S000 (L : Tape) :
    steps (16) ⟨cons false (cons false (cons false (cons false (cons true (cons true (cons false (L))))))), cons true (cons true (blank)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L))))))))))), blank, .D⟩ := by
  have h0 : steps 16 ⟨cons false (cons false (cons false (cons false (cons true (cons true (cons false (L))))))), cons true (cons true (blank)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L))))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 16) (by omega) (h0)

/-- The turn at `S <0> 0 <0> 0` in a zone of one block `<1>`, up to the blank end. -/
theorem short1_S000 (L : Tape) :
    steps (57) ⟨cons false (cons false (cons false (cons false (cons true (cons true (cons false (L))))))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L)))))))))))))), blank, .D⟩ := by
  have h0 : steps 40 ⟨cons false (cons false (cons false (cons false (cons true (cons true (cons false (L))))))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (L))))), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))))), .E⟩ := rfl
  have h1 : steps 17 ⟨cons true (cons false (cons true (cons true (cons false (L))))), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))))), .E⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L)))))))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 40 + (17)) (by omega) (steps_seq trans h0 (h1))

/-- The turn at `<a> 0 <1> 0` in a zone of one block `<0>`, up to the blank end. -/
theorem short0_a010 (a : Nat) (L : Tape) :
    steps (16) ⟨cons false (cons false (cons true (cons false (rep (a) [false, true] (L))))), cons true (cons true (blank)), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (rep (a) [false, true] (L))))))), blank, .D⟩ := by
  have h0 : steps 16 ⟨cons false (cons false (cons true (cons false (rep (a) [false, true] (L))))), cons true (cons true (blank)), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (rep (a) [false, true] (L))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 16) (by omega) (h0)

/-- The turn at `<a> 0 <1> 0` in a zone of one block `<1>`, up to the blank end. -/
theorem short1_a010 (a : Nat) (L : Tape) :
    steps (18) ⟨cons false (cons false (cons true (cons false (rep (a) [false, true] (L))))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (a) [false, true] (L))))))))), blank, .D⟩ := by
  have h0 : steps 18 ⟨cons false (cons false (cons true (cons false (rep (a) [false, true] (L))))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (a) [false, true] (L))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 18) (by omega) (h0)

/-- The turn at `<x+2> 1 <1> 0` in a zone of one block `<0>`, up to the blank end. -/
theorem short0_x110 (x : Nat) (L : Tape) :
    steps (32) ⟨cons false (cons false (cons true (cons true (rep (x + 2) [false, true] (L))))), cons true (cons true (blank)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (x + 1) [false, true] (L))))))))))), blank, .D⟩ := by
  have h0 : steps 32 ⟨cons false (cons false (cons true (cons true (rep (x + 2) [false, true] (L))))), cons true (cons true (blank)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (x + 1) [false, true] (L))))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 32) (by omega) (h0)

/-- The turn at `S 1 <1> 0` in a zone of one block `<0>`, up to the blank end. -/
theorem short0_S110 (L : Tape) :
    steps (36) ⟨cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (cons false (L))))))))), cons true (cons true (blank)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L))))))))))))), blank, .D⟩ := by
  have h0 : steps 36 ⟨cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (cons false (L))))))))), cons true (cons true (blank)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L))))))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 36) (by omega) (h0)

/-- The turn at `S <1> 1 <1> 0` in a zone of one block `<0>`, up to the blank end. -/
theorem short0_S1110 (L : Tape) :
    steps (32) ⟨cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (L))))))))))), cons true (cons true (blank)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (L))))))))))))))), blank, .D⟩ := by
  have h0 : steps 32 ⟨cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (L))))))))))), cons true (cons true (blank)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (L))))))))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 32) (by omega) (h0)

/-- The turn at `S <1> 1 <1> 0` in a zone of one block `<1>`, up to the blank end. -/
theorem short1_S1110 (L : Tape) :
    steps (83) ⟨cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (L))))))))))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L)))))))))))))))))), blank, .D⟩ := by
  have h0 : steps 40 ⟨cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (L))))))))))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (L))))))))))))), cons false (cons false (cons false (cons false (blank)))), .C⟩ := rfl
  have h1 : steps 40 ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (L))))))))))))), cons false (cons false (cons false (cons false (blank)))), .C⟩ = some ⟨cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L))))))))))))))), cons true (cons false (cons true (blank))), .E⟩ := rfl
  have h2 : steps 3 ⟨cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L))))))))))))))), cons true (cons false (cons true (blank))), .E⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (L)))))))))))))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 40 + (40 + (3))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The turn at `0 <0> 1 <0> 1 <0> 1` in a zone of one block `<0>`, up to the blank end. -/
theorem short0_frozen3 (L : Tape) :
    steps (4) ⟨cons true (cons true (cons true (cons false (L)))), cons true (cons true (blank)), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons true (cons false (L)))))), blank, .D⟩ := by
  have h0 : steps 4 ⟨cons true (cons true (cons true (cons false (L)))), cons true (cons true (blank)), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons true (cons false (L)))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 4) (by omega) (h0)

/-- The turn at `0 <0> 1 <0> 1 <0> 1` in a zone of one block `<1>`, up to the blank end. -/
theorem short1_frozen3 (L : Tape) :
    steps (6) ⟨cons true (cons true (cons true (cons false (L)))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))), blank, .D⟩ := by
  have h0 : steps 6 ⟨cons true (cons true (cons true (cons false (L)))), cons true (cons true (cons false (cons true (blank)))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (L)))))))), blank, .D⟩ := rfl
  exact steps_congr trans (a := 6) (by omega) (h0)

/-- The last block was 1: two more units on the block before it. -/
theorem end_one (L : Tape) :
    steps (19) ⟨L, cons true (cons false (cons true (blank))), .D⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (L))))), blank, .E⟩ := by
  have h0 : steps 19 ⟨L, cons true (cons false (cons true (blank))), .D⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (L))))), blank, .E⟩ := rfl
  exact steps_congr trans (a := 19) (by omega) (h0)

/-- The last block was 0: the defect freezes as `0 <0> 1 <0> 1`. -/
theorem end_zero (L : Tape) :
    steps (4) ⟨L, cons true (blank), .D⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), blank, .E⟩ := by
  have h0 : steps 4 ⟨L, cons true (blank), .D⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), blank, .E⟩ := rfl
  exact steps_congr trans (a := 4) (by omega) (h0)

/-- The signal meets `<1> 0 <0> 1 <0> 1 <0> 1 <1> 0` at the left end of the tape: `F` comes to read a 1. -/
theorem cluster_run (R : Tape) :
    steps (99) ⟨cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons true (blank))))))))), cons true (cons true (R)), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (blank)))))))))))))))), cons true (R), .F⟩ := by
  have h0 : steps 40 ⟨cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons true (blank))))))))), cons true (cons true (R)), .A⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (cons true (blank)))))), cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (R)))))))), .C⟩ := rfl
  have h1 : steps 40 ⟨cons true (cons false (cons false (cons true (cons false (cons true (blank)))))), cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (R)))))))), .C⟩ = some ⟨cons true (blank), cons false (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R)))))))))))))))), .C⟩ := rfl
  have h2 : steps 19 ⟨cons true (blank), cons false (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R)))))))))))))))), .C⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (blank)))))))))))))))), cons true (R), .F⟩ := rfl
  exact steps_congr trans (a := 40 + (40 + (19))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

end H3006
