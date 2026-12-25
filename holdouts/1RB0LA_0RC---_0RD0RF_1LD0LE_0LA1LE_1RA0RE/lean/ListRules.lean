import Machine

/-! # 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE: the cell rules of the map on lists

Written by `py/list_rules.py` (`bbtools.symtm.prove`); every theorem is a chain of `rfl` steps and shift rules. -/

namespace H25624

open TM

/-- a single 1 on the left, first block empty (k = 0) -/
theorem mPop0Z (L R : Tape) :
    steps (9) ⟨cons true (cons false (cons false (L))), cons false (cons false (R)), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons true (R))))), .E⟩ := by
  have h0 : steps 9 ⟨cons true (cons false (cons false (L))), cons false (cons false (R)), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons true (R))))), .E⟩ := rfl
  exact steps_congr trans (a := 9) (by omega) (h0)

/-- a single 1 on the left, first block empty (k + 1) -/
theorem mPop0S (k : Nat) (L R : Tape) :
    steps (k + 10) ⟨cons true (cons false (cons true (rep (k) [true] (cons false (L))))), cons false (cons false (R)), .E⟩ = some ⟨L, cons false (cons true (rep (k) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ := by
  have h0 : steps 9 ⟨cons true (cons false (cons true (rep (k) [true] (cons false (L))))), cons false (cons false (R)), .E⟩ = some ⟨rep (k) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true] R), .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true] R)), .E⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((k) * 1) ⟨rep (k) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ = some ⟨cons false (L), cons true (rep (k) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ :=
    g1 (k) (cons false (L)) (cons false (cons true (cons true (cons true (R)))))
  have h2 : steps 1 ⟨cons false (L), cons true (rep (k) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ = some ⟨L, cons false (cons true (rep (k) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ := rfl
  exact steps_congr trans (a := 9 + ((k) * 1 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- a single 1 on the left, first block a + 1 (a = 0) -/
theorem mPopPZ (k : Nat) (L R : Tape) :
    steps (k + 15) ⟨cons true (cons false (rep (k) [true] (cons false (L)))), cons false (cons true (cons false (R))), .E⟩ = some ⟨L, cons false (cons true (rep (k) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ := by
  have h0 : steps 14 ⟨cons true (cons false (rep (k) [true] (cons false (L)))), cons false (cons true (cons false (R))), .E⟩ = some ⟨rep (k) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true] R), .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true] R)), .E⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((k) * 1) ⟨rep (k) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ = some ⟨cons false (L), cons true (rep (k) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ :=
    g1 (k) (cons false (L)) (cons false (cons true (cons true (cons true (R)))))
  have h2 : steps 1 ⟨cons false (L), cons true (rep (k) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ = some ⟨L, cons false (cons true (rep (k) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ := rfl
  exact steps_congr trans (a := 14 + ((k) * 1 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- a single 1 on the left, first block a + 1 (a + 1) -/
theorem mPopPS (a k : Nat) (L R : Tape) :
    steps (6 * a + k + 21) ⟨cons true (cons false (rep (k) [true] (cons false (L)))), cons false (rep (a + 2) [true] (cons false (R))), .E⟩ = some ⟨L, cons false (cons true (rep (k) [true] (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R))))))))), .E⟩ := by
  have h0 : steps 5 ⟨cons true (cons false (rep (k) [true] (cons false (L)))), cons false (rep (a + 2) [true] (cons false (R))), .E⟩ = some ⟨cons false (cons false (cons true (rep (k) [true] (cons false (L))))), rep (a + 2) [true] (cons false (R)), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 5 ⟨app [false, false] L, app [true] R, .D⟩ = some ⟨app [false, false] (app [true] L), R, .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 5) ⟨(cons false (cons false (L))), rep n [true] R, .D⟩ = some ⟨(cons false (cons false (rep n [true] L))), R, .D⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((a + 2) * 5) ⟨cons false (cons false (cons true (rep (k) [true] (cons false (L))))), rep (a + 2) [true] (cons false (R)), .D⟩ = some ⟨cons false (cons false (rep (a + 2) [true] (cons true (rep (k) [true] (cons false (L)))))), cons false (R), .D⟩ :=
    g1 (a + 2) (cons true (rep (k) [true] (cons false (L)))) (cons false (R))
  have h2 : steps 4 ⟨cons false (cons false (rep (a + 2) [true] (cons true (rep (k) [true] (cons false (L)))))), cons false (R), .D⟩ = some ⟨rep (a) [true] (cons true (rep (k) [true] (cons false (L)))), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ := rfl
  have c3 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true] R), .E⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true] R)), .E⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((a) * 1) ⟨rep (a) [true] (cons true (rep (k) [true] (cons false (L)))), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ = some ⟨cons true (rep (k) [true] (cons false (L))), cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ :=
    g3 (a) (cons true (rep (k) [true] (cons false (L)))) (cons false (cons true (cons true (cons true (R)))))
  have h4 : steps 1 ⟨cons true (rep (k) [true] (cons false (L))), cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ = some ⟨rep (k) [true] (cons false (L)), cons true (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ := rfl
  have c5 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true] R), .E⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true] R)), .E⟩ := fun n => cross_l trans c5 n
  have h5 : steps ((k) * 1) ⟨rep (k) [true] (cons false (L)), cons true (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ = some ⟨cons false (L), cons true (rep (k) [true] (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))))), .E⟩ :=
    g5 (k) (cons false (L)) (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))))
  have h6 : steps 1 ⟨cons false (L), cons true (rep (k) [true] (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))))), .E⟩ = some ⟨L, cons false (cons true (rep (k) [true] (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 5 + ((a + 2) * 5 + (4 + ((a) * 1 + (1 + ((k) * 1 + (1))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- two 1s on the left (k = 0) -/
theorem mSplitZ (L R : Tape) :
    steps (10) ⟨cons true (cons true (cons false (cons false (L)))), cons false (R), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons true (R))))), .E⟩ := by
  have h0 : steps 10 ⟨cons true (cons true (cons false (cons false (L)))), cons false (R), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons true (R))))), .E⟩ := rfl
  exact steps_congr trans (a := 10) (by omega) (h0)

/-- two 1s on the left (k + 1) -/
theorem mSplitS (k : Nat) (L R : Tape) :
    steps (k + 11) ⟨cons true (cons true (cons false (cons true (rep (k) [true] (cons false (L)))))), cons false (R), .E⟩ = some ⟨L, cons false (cons true (rep (k) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ := by
  have h0 : steps 10 ⟨cons true (cons true (cons false (cons true (rep (k) [true] (cons false (L)))))), cons false (R), .E⟩ = some ⟨rep (k) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true] R), .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true] R)), .E⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((k) * 1) ⟨rep (k) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ = some ⟨cons false (L), cons true (rep (k) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ :=
    g1 (k) (cons false (L)) (cons false (cons true (cons true (cons true (R)))))
  have h2 : steps 1 ⟨cons false (L), cons true (rep (k) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ = some ⟨L, cons false (cons true (rep (k) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ := rfl
  exact steps_congr trans (a := 10 + ((k) * 1 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- j + 3 1s on the left (k = 0) (j = 0) -/
theorem mSplit3ZZ (L R : Tape) :
    steps (11) ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons false (R), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons true (cons false (R)))))), .E⟩ := by
  have h0 : steps 11 ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons false (R), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons true (cons false (R)))))), .E⟩ := rfl
  exact steps_congr trans (a := 11) (by omega) (h0)

/-- j + 3 1s on the left (k = 0) (j + 1) -/
theorem mSplit3ZS (j : Nat) (L R : Tape) :
    steps (j + 12) ⟨cons true (rep (j) [true] (cons true (cons true (cons true (cons false (cons false (L))))))), cons false (R), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons true (cons false (rep (j) [false] (cons false (R)))))))), .E⟩ := by
  have h0 : steps 1 ⟨cons true (rep (j) [true] (cons true (cons true (cons true (cons false (cons false (L))))))), cons false (R), .E⟩ = some ⟨rep (j) [true] (cons true (cons true (cons true (cons false (cons false (L)))))), cons true (cons false (R)), .A⟩ := rfl
  have c1 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [false] R), .A⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .A⟩ = some ⟨L, (cons true (rep n [false] R)), .A⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((j) * 1) ⟨rep (j) [true] (cons true (cons true (cons true (cons false (cons false (L)))))), cons true (cons false (R)), .A⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons true (rep (j) [false] (cons false (R))), .A⟩ :=
    g1 (j) (cons true (cons true (cons true (cons false (cons false (L)))))) (cons false (R))
  have h2 : steps 11 ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons true (rep (j) [false] (cons false (R))), .A⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons true (cons false (rep (j) [false] (cons false (R)))))))), .E⟩ := rfl
  exact steps_congr trans (a := 1 + ((j) * 1 + (11))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- j + 3 1s on the left (k + 1) (j = 0) -/
theorem mSplit3SZ (k : Nat) (L R : Tape) :
    steps (k + 12) ⟨cons true (cons true (cons true (cons false (cons true (rep (k) [true] (cons false (L))))))), cons false (R), .E⟩ = some ⟨L, cons false (cons true (rep (k) [true] (cons false (cons true (cons true (cons true (cons false (R)))))))), .E⟩ := by
  have h0 : steps 11 ⟨cons true (cons true (cons true (cons false (cons true (rep (k) [true] (cons false (L))))))), cons false (R), .E⟩ = some ⟨rep (k) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (cons false (R)))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true] R), .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true] R)), .E⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((k) * 1) ⟨rep (k) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (cons false (R)))))), .E⟩ = some ⟨cons false (L), cons true (rep (k) [true] (cons false (cons true (cons true (cons true (cons false (R))))))), .E⟩ :=
    g1 (k) (cons false (L)) (cons false (cons true (cons true (cons true (cons false (R))))))
  have h2 : steps 1 ⟨cons false (L), cons true (rep (k) [true] (cons false (cons true (cons true (cons true (cons false (R))))))), .E⟩ = some ⟨L, cons false (cons true (rep (k) [true] (cons false (cons true (cons true (cons true (cons false (R)))))))), .E⟩ := rfl
  exact steps_congr trans (a := 11 + ((k) * 1 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- j + 3 1s on the left (k + 1) (j + 1) -/
theorem mSplit3SS (j k : Nat) (L R : Tape) :
    steps (j + k + 13) ⟨cons true (rep (j) [true] (cons true (cons true (cons true (cons false (cons true (rep (k) [true] (cons false (L))))))))), cons false (R), .E⟩ = some ⟨L, cons false (cons true (rep (k) [true] (cons false (cons true (cons true (cons true (cons false (rep (j) [false] (cons false (R)))))))))), .E⟩ := by
  have h0 : steps 1 ⟨cons true (rep (j) [true] (cons true (cons true (cons true (cons false (cons true (rep (k) [true] (cons false (L))))))))), cons false (R), .E⟩ = some ⟨rep (j) [true] (cons true (cons true (cons true (cons false (cons true (rep (k) [true] (cons false (L)))))))), cons true (cons false (R)), .A⟩ := rfl
  have c1 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [false] R), .A⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .A⟩ = some ⟨L, (cons true (rep n [false] R)), .A⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((j) * 1) ⟨rep (j) [true] (cons true (cons true (cons true (cons false (cons true (rep (k) [true] (cons false (L)))))))), cons true (cons false (R)), .A⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (rep (k) [true] (cons false (L))))))), cons true (rep (j) [false] (cons false (R))), .A⟩ :=
    g1 (j) (cons true (cons true (cons true (cons false (cons true (rep (k) [true] (cons false (L)))))))) (cons false (R))
  have h2 : steps 11 ⟨cons true (cons true (cons true (cons false (cons true (rep (k) [true] (cons false (L))))))), cons true (rep (j) [false] (cons false (R))), .A⟩ = some ⟨rep (k) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (cons false (rep (j) [false] (cons false (R)))))))), .E⟩ := rfl
  have c3 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true] R), .E⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true] R)), .E⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((k) * 1) ⟨rep (k) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (cons false (rep (j) [false] (cons false (R)))))))), .E⟩ = some ⟨cons false (L), cons true (rep (k) [true] (cons false (cons true (cons true (cons true (cons false (rep (j) [false] (cons false (R))))))))), .E⟩ :=
    g3 (k) (cons false (L)) (cons false (cons true (cons true (cons true (cons false (rep (j) [false] (cons false (R))))))))
  have h4 : steps 1 ⟨cons false (L), cons true (rep (k) [true] (cons false (cons true (cons true (cons true (cons false (rep (j) [false] (cons false (R))))))))), .E⟩ = some ⟨L, cons false (cons true (rep (k) [true] (cons false (cons true (cons true (cons true (cons false (rep (j) [false] (cons false (R)))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 1 + ((j) * 1 + (11 + ((k) * 1 + (1))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- no 1 on the left: a sweep begins -/
theorem mOpen (L R : Tape) :
    steps (3) ⟨cons false (L), cons false (R), .E⟩ = some ⟨cons false (cons true (L)), R, .C⟩ := by
  have h0 : steps 3 ⟨cons false (L), cons false (R), .E⟩ = some ⟨cons false (cons true (L)), R, .C⟩ := rfl
  exact steps_congr trans (a := 3) (by omega) (h0)

/-- two 1s of a block of at least 3 are swept -/
theorem mPair (L R : Tape) :
    steps (6) ⟨cons false (L), cons true (cons true (cons true (R))), .C⟩ = some ⟨cons false (cons true (cons false (L))), cons true (R), .C⟩ := by
  have h0 : steps 6 ⟨cons false (L), cons true (cons true (cons true (R))), .C⟩ = some ⟨cons false (cons true (cons false (L))), cons true (R), .C⟩ := rfl
  exact steps_congr trans (a := 6) (by omega) (h0)

/-- the last two 1s of a block: the sweep goes on -/
theorem mCross (L R : Tape) :
    steps (5) ⟨cons false (L), cons true (cons true (cons false (R))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), R, .C⟩ := by
  have h0 : steps 5 ⟨cons false (L), cons true (cons true (cons false (R))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), R, .C⟩ := rfl
  exact steps_congr trans (a := 5) (by omega) (h0)

/-- the last single 1 of a block, next block 1: the sweep ends -/
theorem mStop1 (L R : Tape) :
    steps (11) ⟨cons false (cons true (L)), cons true (cons false (cons true (cons false (R)))), .C⟩ = some ⟨cons true (L), cons false (cons false (cons true (cons true (cons true (R))))), .E⟩ := by
  have h0 : steps 11 ⟨cons false (cons true (L)), cons true (cons false (cons true (cons false (R)))), .C⟩ = some ⟨cons true (L), cons false (cons false (cons true (cons true (cons true (R))))), .E⟩ := rfl
  exact steps_congr trans (a := 11) (by omega) (h0)

/-- the last single 1 of a block, next block 2: the sweep ends -/
theorem mStop2 (L R : Tape) :
    steps (17) ⟨cons false (cons true (L)), cons true (cons false (cons true (cons true (cons false (R))))), .C⟩ = some ⟨cons true (L), cons false (cons true (cons false (cons true (cons true (cons true (R)))))), .E⟩ := by
  have h0 : steps 17 ⟨cons false (cons true (L)), cons true (cons false (cons true (cons true (cons false (R))))), .C⟩ = some ⟨cons true (L), cons false (cons true (cons false (cons true (cons true (cons true (R)))))), .E⟩ := rfl
  exact steps_congr trans (a := 17) (by omega) (h0)

/-- the last single 1 of a block, next block a + 3: the sweep ends -/
theorem mStop3 (a : Nat) (L R : Tape) :
    steps (6 * a + 23) ⟨cons false (cons true (L)), cons true (cons false (rep (a + 3) [true] (cons false (R)))), .C⟩ = some ⟨cons true (L), cons false (cons true (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))))), .E⟩ := by
  have h0 : steps 7 ⟨cons false (cons true (L)), cons true (cons false (rep (a + 3) [true] (cons false (R)))), .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons true (L))))), rep (a + 2) [true] (cons false (R)), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 5 ⟨app [false, false] L, app [true] R, .D⟩ = some ⟨app [false, false] (app [true] L), R, .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 5) ⟨(cons false (cons false (L))), rep n [true] R, .D⟩ = some ⟨(cons false (cons false (rep n [true] L))), R, .D⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((a + 2) * 5) ⟨cons false (cons false (cons true (cons false (cons true (L))))), rep (a + 2) [true] (cons false (R)), .D⟩ = some ⟨cons false (cons false (rep (a + 2) [true] (cons true (cons false (cons true (L)))))), cons false (R), .D⟩ :=
    g1 (a + 2) (cons true (cons false (cons true (L)))) (cons false (R))
  have h2 : steps 4 ⟨cons false (cons false (rep (a + 2) [true] (cons true (cons false (cons true (L)))))), cons false (R), .D⟩ = some ⟨rep (a) [true] (cons true (cons false (cons true (L)))), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ := rfl
  have c3 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true] R), .E⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true] R)), .E⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((a) * 1) ⟨rep (a) [true] (cons true (cons false (cons true (L)))), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ = some ⟨cons true (cons false (cons true (L))), cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ :=
    g3 (a) (cons true (cons false (cons true (L)))) (cons false (cons true (cons true (cons true (R)))))
  have h4 : steps 2 ⟨cons true (cons false (cons true (L))), cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ = some ⟨cons true (L), cons false (cons true (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))))), .E⟩ := rfl
  exact steps_congr trans (a := 7 + ((a + 2) * 5 + (4 + ((a) * 1 + (2))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- the last single 1 of a block, then two empty blocks -/
theorem mEdge (L R : Tape) :
    steps (4) ⟨cons false (L), cons true (cons false (cons false (cons false (R)))), .C⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (L))))), R, .C⟩ := by
  have h0 : steps 4 ⟨cons false (L), cons true (cons false (cons false (cons false (R)))), .C⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (L))))), R, .C⟩ := rfl
  exact steps_congr trans (a := 4) (by omega) (h0)

/-- the block is empty, and the next one too (x = 0) -/
theorem mMerge0Z (L R : Tape) :
    steps (5) ⟨cons false (cons true (cons false (L))), cons false (cons false (R)), .C⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons true (R))))), .E⟩ := by
  have h0 : steps 5 ⟨cons false (cons true (cons false (L))), cons false (cons false (R)), .C⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons true (R))))), .E⟩ := rfl
  exact steps_congr trans (a := 5) (by omega) (h0)

/-- the block is empty, and the next one too (x + 1) -/
theorem mMerge0S (x : Nat) (L R : Tape) :
    steps (x + 6) ⟨cons false (cons true (cons true (rep (x) [true] (cons false (L))))), cons false (cons false (R)), .C⟩ = some ⟨L, cons false (cons true (rep (x) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ := by
  have h0 : steps 5 ⟨cons false (cons true (cons true (rep (x) [true] (cons false (L))))), cons false (cons false (R)), .C⟩ = some ⟨rep (x) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true] R), .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true] R)), .E⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((x) * 1) ⟨rep (x) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ = some ⟨cons false (L), cons true (rep (x) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ :=
    g1 (x) (cons false (L)) (cons false (cons true (cons true (cons true (R)))))
  have h2 : steps 1 ⟨cons false (L), cons true (rep (x) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ = some ⟨L, cons false (cons true (rep (x) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ := rfl
  exact steps_congr trans (a := 5 + ((x) * 1 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- the block is empty, the next one is a + 1 (a = 0) -/
theorem mMergePZ (x : Nat) (L R : Tape) :
    steps (x + 11) ⟨cons false (cons true (rep (x) [true] (cons false (L)))), cons false (cons true (cons false (R))), .C⟩ = some ⟨L, cons false (cons true (rep (x) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ := by
  have h0 : steps 10 ⟨cons false (cons true (rep (x) [true] (cons false (L)))), cons false (cons true (cons false (R))), .C⟩ = some ⟨rep (x) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true] R), .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true] R)), .E⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((x) * 1) ⟨rep (x) [true] (cons false (L)), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ = some ⟨cons false (L), cons true (rep (x) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ :=
    g1 (x) (cons false (L)) (cons false (cons true (cons true (cons true (R)))))
  have h2 : steps 1 ⟨cons false (L), cons true (rep (x) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ = some ⟨L, cons false (cons true (rep (x) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ := rfl
  exact steps_congr trans (a := 10 + ((x) * 1 + (1))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- the block is empty, the next one is a + 1 (a + 1) -/
theorem mMergePS (a x : Nat) (L R : Tape) :
    steps (6 * a + x + 17) ⟨cons false (cons true (rep (x) [true] (cons false (L)))), cons false (rep (a + 2) [true] (cons false (R))), .C⟩ = some ⟨L, cons false (cons true (rep (x) [true] (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R))))))))), .E⟩ := by
  have h0 : steps 1 ⟨cons false (cons true (rep (x) [true] (cons false (L)))), cons false (rep (a + 2) [true] (cons false (R))), .C⟩ = some ⟨cons false (cons false (cons true (rep (x) [true] (cons false (L))))), rep (a + 2) [true] (cons false (R)), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 5 ⟨app [false, false] L, app [true] R, .D⟩ = some ⟨app [false, false] (app [true] L), R, .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 5) ⟨(cons false (cons false (L))), rep n [true] R, .D⟩ = some ⟨(cons false (cons false (rep n [true] L))), R, .D⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((a + 2) * 5) ⟨cons false (cons false (cons true (rep (x) [true] (cons false (L))))), rep (a + 2) [true] (cons false (R)), .D⟩ = some ⟨cons false (cons false (rep (a + 2) [true] (cons true (rep (x) [true] (cons false (L)))))), cons false (R), .D⟩ :=
    g1 (a + 2) (cons true (rep (x) [true] (cons false (L)))) (cons false (R))
  have h2 : steps 4 ⟨cons false (cons false (rep (a + 2) [true] (cons true (rep (x) [true] (cons false (L)))))), cons false (R), .D⟩ = some ⟨rep (a) [true] (cons true (rep (x) [true] (cons false (L)))), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ := rfl
  have c3 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true] R), .E⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true] R)), .E⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((a) * 1) ⟨rep (a) [true] (cons true (rep (x) [true] (cons false (L)))), cons true (cons false (cons true (cons true (cons true (R))))), .E⟩ = some ⟨cons true (rep (x) [true] (cons false (L))), cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ :=
    g3 (a) (cons true (rep (x) [true] (cons false (L)))) (cons false (cons true (cons true (cons true (R)))))
  have h4 : steps 1 ⟨cons true (rep (x) [true] (cons false (L))), cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))), .E⟩ = some ⟨rep (x) [true] (cons false (L)), cons true (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ := rfl
  have c5 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true] R), .E⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨rep n [true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true] R)), .E⟩ := fun n => cross_l trans c5 n
  have h5 : steps ((x) * 1) ⟨rep (x) [true] (cons false (L)), cons true (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R))))))), .E⟩ = some ⟨cons false (L), cons true (rep (x) [true] (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))))), .E⟩ :=
    g5 (x) (cons false (L)) (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))))
  have h6 : steps 1 ⟨cons false (L), cons true (rep (x) [true] (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R)))))))), .E⟩ = some ⟨L, cons false (cons true (rep (x) [true] (cons true (rep (a) [true] (cons false (cons true (cons true (cons true (R))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 1 + ((a + 2) * 5 + (4 + ((a) * 1 + (1 + ((x) * 1 + (1))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

end H25624
