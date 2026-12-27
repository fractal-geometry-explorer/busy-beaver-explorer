import Machine

/-!
# 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---: shift rules


Each theorem is written by `tools/py/bbtools/symtm.py` (`prove`) from a symbolic run and holds for every count
and every tape `L`, `R` beyond the cells shown.
-/

namespace H52729

open TM

/-- C crosses 1s to the left. -/
theorem cleft (n : Nat) (L R : Tape) :
    steps (n) ⟨rep (n) [true] (L), cons true (R), .C⟩ = some ⟨L, cons true (rep (n) [true] (R)), .C⟩ := by
  have c0 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true] R), .C⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 1) ⟨rep (n) [true] (L), cons true (R), .C⟩ = some ⟨L, cons true (rep (n) [true] (R)), .C⟩ :=
    cross_l trans c0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 1) (by omega) (h0)

/-- Moving right, D erases 1s. -/
theorem derase (n : Nat) (L R : Tape) :
    steps (n) ⟨L, rep (n) [true] (R), .D⟩ = some ⟨rep (n) [false] (L), R, .D⟩ := by
  have c0 : ∀ L R : Tape, steps 1 ⟨app [] L, app [true] R, .D⟩ = some ⟨app [] (app [false] L), R, .D⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 1) ⟨L, rep (n) [true] (R), .D⟩ = some ⟨rep (n) [false] (L), R, .D⟩ :=
    cross_r trans c0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 1) (by omega) (h0)

/-- Moving left, A and E turn each pair `1 1` into `1 0`. -/
theorem aleft11 (n : Nat) (L R : Tape) :
    steps (2 * n) ⟨rep (n) [true, true] (L), cons true (R), .A⟩ = some ⟨L, cons true (rep (n) [true, false] (R)), .A⟩ := by
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 2) ⟨rep (n) [true, true] (L), cons true (R), .A⟩ = some ⟨L, cons true (rep (n) [true, false] (R)), .A⟩ :=
    cross_l trans c0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 2) (by omega) (h0)

/-- Moving left, A and E erase each pair `1 0`. -/
theorem aleft10 (n : Nat) (L R : Tape) :
    steps (2 * n) ⟨rep (n) [false, true] (L), cons true (R), .A⟩ = some ⟨L, cons true (rep (n) [false, false] (R)), .A⟩ := by
  have c0 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [false, false] R), .A⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 2) ⟨rep (n) [false, true] (L), cons true (R), .A⟩ = some ⟨L, cons true (rep (n) [false, false] (R)), .A⟩ :=
    cross_l trans c0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 2) (by omega) (h0)

/-- Moving left, E and A turn each pair `1 1` into `0 1`. -/
theorem eleft (n : Nat) (L R : Tape) :
    steps (2 * n) ⟨rep (n) [true, true] (L), cons true (R), .E⟩ = some ⟨L, cons true (rep (n) [false, true] (R)), .E⟩ := by
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 2) ⟨rep (n) [true, true] (L), cons true (R), .E⟩ = some ⟨L, cons true (rep (n) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 2) (by omega) (h0)

/-- The counter trip. Right of the start cell the tape is always `0 0 0 1 0^7 (1 0 0 0)^n 1 0 1 1` and then
blank. State F enters it from the left, runs to the far end, adds one block and comes back in state C,
in `16 n + 84` steps, without reading anything to the left (`L` is any tape). -/
theorem trip (n : Nat) (L : Tape) :
    steps (16 * n + 84) ⟨L, cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons false (cons false (cons false (cons false (rep (n) [true, false, false, false] (cons true (cons false (cons true (cons true (cons false (cons false (blank)))))))))))))))))), .F⟩ = some ⟨L, cons true (cons true (cons true (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons false (rep (n) [false, false, true, false] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))))))))))))))))), .C⟩ := by
  have h0 : steps 33 ⟨L, cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons false (cons false (cons false (cons false (rep (n) [true, false, false, false] (cons true (cons false (cons true (cons true (cons false (cons false (blank)))))))))))))))))), .F⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L))))))))))), rep (n) [true, false, false, false] (cons true (cons false (cons true (cons true (cons false (cons false (blank))))))), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 4 ⟨app [] L, app [true, false, false, false] R, .B⟩ = some ⟨app [] (app [true, true, true, false] L), R, .B⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [true, false, false, false] R, .B⟩ = some ⟨(rep n [true, true, true, false] L), R, .B⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((n) * 4) ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L))))))))))), rep (n) [true, false, false, false] (cons true (cons false (cons true (cons true (cons false (cons false (blank))))))), .B⟩ = some ⟨rep (n) [true, true, true, false] (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L)))))))))))), cons true (cons false (cons true (cons true (cons false (cons false (blank)))))), .B⟩ :=
    g1 (n) (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L)))))))))))) (cons true (cons false (cons true (cons true (cons false (cons false (blank)))))))
  have h2 : steps 14 ⟨rep (n) [true, true, true, false] (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L)))))))))))), cons true (cons false (cons true (cons true (cons false (cons false (blank)))))), .B⟩ = some ⟨rep (n) [true, true, true, false] (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L)))))))))))), cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))), .E⟩ := rfl
  have c3 : ∀ L R : Tape, steps 4 ⟨app [true, true, true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true, false, false] R), .E⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, true, true, false] L, (cons false (R)), .E⟩ = some ⟨L, (cons false (rep n [false, true, false, false] R)), .E⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((n) * 4) ⟨rep (n) [true, true, true, false] (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L)))))))))))), cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))), .E⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L))))))))))), cons false (rep (n) [false, true, false, false] (cons false (cons true (cons false (cons true (cons true (cons false (blank)))))))), .E⟩ :=
    g3 (n) (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L)))))))))))) (cons false (cons true (cons false (cons true (cons true (cons false (blank)))))))
  have h4 : steps 7 ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L))))))))))), cons false (rep (n) [false, true, false, false] (cons false (cons true (cons false (cons true (cons true (cons false (blank)))))))), .E⟩ = some ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L)))))))))))), rep (n) [false, true, false, false] (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))), .A⟩ := rfl
  have c5 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true, false, false] R, .A⟩ = some ⟨app [] (app [true, true, false, true] L), R, .A⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [false, true, false, false] R, .A⟩ = some ⟨(rep n [true, true, false, true] L), R, .A⟩ := fun n => cross_r trans c5 n
  have h5 : steps ((n) * 4) ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L)))))))))))), rep (n) [false, true, false, false] (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))), .A⟩ = some ⟨rep (n) [true, true, false, true] (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L))))))))))))), cons false (cons true (cons false (cons true (cons true (cons false (blank)))))), .A⟩ :=
    g5 (n) (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L))))))))))))) (cons false (cons true (cons false (cons true (cons true (cons false (blank)))))))
  have h6 : steps 16 ⟨rep (n) [true, true, false, true] (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L))))))))))))), cons false (cons true (cons false (cons true (cons true (cons false (blank)))))), .A⟩ = some ⟨rep (n) [true, true, false, true] (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L))))))))))))), cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank)))))))), .A⟩ := rfl
  have c7 : ∀ L R : Tape, steps 4 ⟨app [true, true, false, true] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [false, false, true, false] R), .A⟩ := fun _ _ => rfl
  have g7 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, true, false, true] L, (cons true (R)), .A⟩ = some ⟨L, (cons true (rep n [false, false, true, false] R)), .A⟩ := fun n => cross_l trans c7 n
  have h7 : steps ((n) * 4) ⟨rep (n) [true, true, false, true] (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L))))))))))))), cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank)))))))), .A⟩ = some ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L)))))))))))), cons true (rep (n) [false, false, true, false] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))))), .A⟩ :=
    g7 (n) (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L))))))))))))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))))
  have h8 : steps 14 ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (L)))))))))))), cons true (rep (n) [false, false, true, false] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))))), .A⟩ = some ⟨L, cons true (cons true (cons true (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons false (rep (n) [false, false, true, false] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))))))))))))))))), .C⟩ := rfl
  exact steps_congr trans (a := 33 + ((n) * 4 + (14 + ((n) * 4 + (7 + ((n) * 4 + (16 + ((n) * 4 + (14))))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (steps_seq trans h6 (steps_seq trans h7 (h8)))))))))

end H52729
