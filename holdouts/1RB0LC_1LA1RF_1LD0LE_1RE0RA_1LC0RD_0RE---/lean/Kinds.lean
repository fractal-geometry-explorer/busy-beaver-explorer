import Machine

/-! Every segment run cell by cell, between two applications of the mover lemmas, in the accelerated exact run of `py/block_sim.py` to step 1e74 (2084 patterns), as a lemma with its counts as variables; written by `py/gen_kinds.py`. -/

namespace H71372

open TM

/-- Kind 1 (1923 times to step 1e74, first at step 2.74e+05; segments E0 gC C1 op gE E1 D0): `L 0 0 1 1 0 (01)^m0+1 1 (01)^a0+1 E> 0^inf` becomes `L 0 0 1 1 0 (01)^m0 0 0 1 0 (10)^a0 1 0 1 E> 0^inf`. -/
theorem kind1 (a0 m0 : Nat) (L : Tape) :
    steps (4 * a0 + 10) ⟨rep (a0 + 1) [true, false] (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), blank, .E⟩ = some ⟨cons true (cons false (cons true (rep (a0) [false, true] (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))))), blank, .E⟩ := by
  have hn : 1 + (0 + ((a0) * 2 + (6 + (0 + ((a0) * 2 + (3)))))) = 4 * a0 + 10 := by omega
  have h0 : steps 1 ⟨rep (a0 + 1) [true, false] (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), blank, .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (a0) [true, false] (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (blank)), .C⟩ = some ⟨rep (a0) [false, true] (cons false (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a0) [true, false] (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) = rep (a0) [false, true] (cons false (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) from
      rep_rotate (a0) [false] [true, false] [false, true] rfl (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((a0) * 2) ⟨rep (a0) [false, true] (cons false (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (blank)), .C⟩ = some ⟨cons false (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons true (rep (a0) [true, false] (cons true (blank))), .C⟩ :=
    cross_l trans c2 (a0) (cons false (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) (cons true (blank))
  have h3 : steps 6 ⟨cons false (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons true (rep (a0) [true, false] (cons true (blank))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons false (rep (a0) [true, false] (cons true (blank))), .D⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons false (rep (a0) [true, false] (cons true (blank))), .D⟩ = some ⟨cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), rep (a0) [false, true] (cons false (cons true (blank))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (a0) [true, false] (cons true (blank))) = rep (a0) [false, true] (cons false (cons true (blank))) from
      rep_rotate (a0) [false] [true, false] [false, true] rfl (cons true (blank))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have h5 : steps ((a0) * 2) ⟨cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), rep (a0) [false, true] (cons false (cons true (blank))), .D⟩ = some ⟨rep (a0) [false, true] (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))), cons false (cons true (blank)), .D⟩ :=
    cross_r trans c5 (a0) (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))) (cons false (cons true (blank)))
  have h6 : steps 3 ⟨rep (a0) [false, true] (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))), cons false (cons true (blank)), .D⟩ = some ⟨cons true (cons false (cons true (rep (a0) [false, true] (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- Kind 2 (1797 times to step 1e74, first at step 2.74e+05; segments E0 gC C0 op D1 A1 C0 D0 gE E1 D0): `L 0 0 1 1 0 (01)^m0+1 0 (01)^a0+1 E> 0^inf` becomes `L 0 0 1 1 0 (01)^m0 1 0 1 0 (10)^a0 1 0 1 E> 0^inf`. -/
theorem kind2 (a0 m0 : Nat) (L : Tape) :
    steps (4 * a0 + 14) ⟨rep (a0 + 1) [true, false] (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), blank, .E⟩ = some ⟨cons true (cons false (cons true (rep (a0) [false, true] (cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))))), blank, .E⟩ := by
  have hn : 1 + (0 + ((a0) * 2 + (10 + (0 + ((a0) * 2 + (3)))))) = 4 * a0 + 14 := by omega
  have h0 : steps 1 ⟨rep (a0 + 1) [true, false] (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), blank, .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (a0) [true, false] (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (blank)), .C⟩ = some ⟨rep (a0) [false, true] (cons false (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a0) [true, false] (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) = rep (a0) [false, true] (cons false (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) from
      rep_rotate (a0) [false] [true, false] [false, true] rfl (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((a0) * 2) ⟨rep (a0) [false, true] (cons false (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (blank)), .C⟩ = some ⟨cons false (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons true (rep (a0) [true, false] (cons true (blank))), .C⟩ :=
    cross_l trans c2 (a0) (cons false (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) (cons true (blank))
  have h3 : steps 10 ⟨cons false (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons true (rep (a0) [true, false] (cons true (blank))), .C⟩ = some ⟨cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons false (rep (a0) [true, false] (cons true (blank))), .D⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons false (rep (a0) [true, false] (cons true (blank))), .D⟩ = some ⟨cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), rep (a0) [false, true] (cons false (cons true (blank))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (a0) [true, false] (cons true (blank))) = rep (a0) [false, true] (cons false (cons true (blank))) from
      rep_rotate (a0) [false] [true, false] [false, true] rfl (cons true (blank))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have h5 : steps ((a0) * 2) ⟨cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), rep (a0) [false, true] (cons false (cons true (blank))), .D⟩ = some ⟨rep (a0) [false, true] (cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))), cons false (cons true (blank)), .D⟩ :=
    cross_r trans c5 (a0) (cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))) (cons false (cons true (blank)))
  have h6 : steps 3 ⟨rep (a0) [false, true] (cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))), cons false (cons true (blank)), .D⟩ = some ⟨cons true (cons false (cons true (rep (a0) [false, true] (cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- Kind 3 (517 times to step 1e74, first at step 2.74e+05; segments E0 gC C1 gE E1 D0): `L (01)^a2+1 1 (01)^a0+1 E> 0^inf` becomes `L (01)^a2 0 0 1 0 (10)^a0 1 0 1 E> 0^inf`. -/
theorem kind3 (a0 a2 : Nat) (L : Tape) :
    steps (4 * a0 + 10) ⟨rep (a0 + 1) [true, false] (cons true (rep (a2 + 1) [true, false] (L))), blank, .E⟩ = some ⟨cons true (cons false (cons true (rep (a0) [false, true] (cons false (cons true (cons false (cons false (rep (a2) [true, false] (L))))))))), blank, .E⟩ := by
  have hn : 1 + (0 + ((a0) * 2 + (6 + (0 + ((a0) * 2 + (3)))))) = 4 * a0 + 10 := by omega
  have h0 : steps 1 ⟨rep (a0 + 1) [true, false] (cons true (rep (a2 + 1) [true, false] (L))), blank, .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons true (rep (a2 + 1) [true, false] (L)))), cons true (cons true (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (a0) [true, false] (cons true (rep (a2 + 1) [true, false] (L)))), cons true (cons true (blank)), .C⟩ = some ⟨rep (a0) [false, true] (cons false (cons true (rep (a2 + 1) [true, false] (L)))), cons true (cons true (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a0) [true, false] (cons true (rep (a2 + 1) [true, false] (L)))) = rep (a0) [false, true] (cons false (cons true (rep (a2 + 1) [true, false] (L)))) from
      rep_rotate (a0) [false] [true, false] [false, true] rfl (cons true (rep (a2 + 1) [true, false] (L)))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((a0) * 2) ⟨rep (a0) [false, true] (cons false (cons true (rep (a2 + 1) [true, false] (L)))), cons true (cons true (blank)), .C⟩ = some ⟨cons false (cons true (rep (a2 + 1) [true, false] (L))), cons true (rep (a0) [true, false] (cons true (blank))), .C⟩ :=
    cross_l trans c2 (a0) (cons false (cons true (rep (a2 + 1) [true, false] (L)))) (cons true (blank))
  have h3 : steps 6 ⟨cons false (cons true (rep (a2 + 1) [true, false] (L))), cons true (rep (a0) [true, false] (cons true (blank))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (rep (a2) [true, false] (L))))), cons false (rep (a0) [true, false] (cons true (blank))), .D⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons true (cons false (cons false (rep (a2) [true, false] (L))))), cons false (rep (a0) [true, false] (cons true (blank))), .D⟩ = some ⟨cons false (cons true (cons false (cons false (rep (a2) [true, false] (L))))), rep (a0) [false, true] (cons false (cons true (blank))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (a0) [true, false] (cons true (blank))) = rep (a0) [false, true] (cons false (cons true (blank))) from
      rep_rotate (a0) [false] [true, false] [false, true] rfl (cons true (blank))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have h5 : steps ((a0) * 2) ⟨cons false (cons true (cons false (cons false (rep (a2) [true, false] (L))))), rep (a0) [false, true] (cons false (cons true (blank))), .D⟩ = some ⟨rep (a0) [false, true] (cons false (cons true (cons false (cons false (rep (a2) [true, false] (L)))))), cons false (cons true (blank)), .D⟩ :=
    cross_r trans c5 (a0) (cons false (cons true (cons false (cons false (rep (a2) [true, false] (L)))))) (cons false (cons true (blank)))
  have h6 : steps 3 ⟨rep (a0) [false, true] (cons false (cons true (cons false (cons false (rep (a2) [true, false] (L)))))), cons false (cons true (blank)), .D⟩ = some ⟨cons true (cons false (cons true (rep (a0) [false, true] (cons false (cons true (cons false (cons false (rep (a2) [true, false] (L))))))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- Kind 4 (238 times to step 1e74, first at step 2.74e+05; segments E0 gC C0 D0 E1 D1 A0 B1 F0 gE E1 D0): `L 0 0 (01)^a0+2 E> 0^inf` becomes `L 1 0 0 1 1 0 (01)^a0 0 1 E> 0^inf`. -/
theorem kind4 (a0 : Nat) (L : Tape) :
    steps (4 * a0 + 14) ⟨rep (a0 + 2) [true, false] (cons false (cons false (L))), blank, .E⟩ = some ⟨cons true (cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (L))))))))), blank, .E⟩ := by
  have hn : 1 + (0 + ((a0 + 1) * 2 + (9 + ((a0) * 2 + (2))))) = 4 * a0 + 14 := by omega
  have h0 : steps 1 ⟨rep (a0 + 2) [true, false] (cons false (cons false (L))), blank, .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons false (cons false (L)))), cons true (cons true (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (a0 + 1) [true, false] (cons false (cons false (L)))), cons true (cons true (blank)), .C⟩ = some ⟨rep (a0 + 1) [false, true] (cons false (cons false (cons false (L)))), cons true (cons true (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a0 + 1) [true, false] (cons false (cons false (L)))) = rep (a0 + 1) [false, true] (cons false (cons false (cons false (L)))) from
      rep_rotate (a0 + 1) [false] [true, false] [false, true] rfl (cons false (cons false (L)))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((a0 + 1) * 2) ⟨rep (a0 + 1) [false, true] (cons false (cons false (cons false (L)))), cons true (cons true (blank)), .C⟩ = some ⟨cons false (cons false (cons false (L))), cons true (rep (a0 + 1) [true, false] (cons true (blank))), .C⟩ :=
    cross_l trans c2 (a0 + 1) (cons false (cons false (cons false (L)))) (cons true (blank))
  have h3 : steps 9 ⟨cons false (cons false (cons false (L))), cons true (rep (a0 + 1) [true, false] (cons true (blank))), .C⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (L)))))), rep (a0) [true, false] (cons true (blank)), .E⟩ := rfl
  have c4 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h4 : steps ((a0) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (L)))))), rep (a0) [true, false] (cons true (blank)), .E⟩ = some ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (L))))))), cons true (blank), .E⟩ :=
    cross_r trans c4 (a0) (cons false (cons true (cons true (cons false (cons false (cons true (L))))))) (cons true (blank))
  have h5 : steps 2 ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (L))))))), cons true (blank), .E⟩ = some ⟨cons true (cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (L))))))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

/-- Kind 5 (134903 times to step 1e74, first at step 2.74e+05; segments E0 C1 op gE E1): `L 0 0 1 1 0 (01)^m0+1 1 E> 0 R` becomes `L 0 0 1 1 0 (01)^m0 0 0 1 0 D> R`. -/
theorem kind5 (m0 : Nat) (L R : Tape) :
    steps (5) ⟨cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))), cons false (R), .E⟩ = some ⟨cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), R, .D⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))), cons false (R), .E⟩ = some ⟨cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), R, .D⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Kind 6 (2789063 times to step 1e74, first at step 2.74e+05; segments D0): `L 0 D> 0^inf` becomes `L 0 1 E> 0^inf`. -/
theorem kind6 (L : Tape) :
    steps (1) ⟨cons false (L), blank, .D⟩ = some ⟨cons true (cons false (L)), blank, .E⟩ := by
  have hn : 1 = 1 := by omega
  have h0 : steps 1 ⟨cons false (L), blank, .D⟩ = some ⟨cons true (cons false (L)), blank, .E⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Kind 7 (1123529 times to step 1e74, first at step 2.74e+05; segments E0 gC C0 op D1 A1 C0 D0 gE E1): `L 0 0 1 1 0 (01)^m0+1 0 (01)^a0+1 E> 0 R` becomes `L 0 0 1 1 0 (01)^m0 1 0 1 (01)^a0+1 0 D> R`. -/
theorem kind7 (a0 m0 : Nat) (L R : Tape) :
    steps (4 * a0 + 13) ⟨rep (a0 + 1) [true, false] (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons false (R), .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))), R, .D⟩ := by
  have hn : (a0 + 1) * 2 + (8 + (0 + ((a0 + 1) * 2 + (1)))) = 4 * a0 + 13 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 1) * 2) ⟨rep (a0 + 1) [true, false] (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons false (R), .E⟩ = some ⟨cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 1) (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))) (R)
  have h1 : steps 8 ⟨cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (rep (a0 + 1) [false, true] (R)), .E⟩ := rfl
  have h2 : steps 0 ⟨cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), rep (a0 + 1) [true, false] (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (a0 + 1) [false, true] (R)) = rep (a0 + 1) [true, false] (cons true (R)) from
      rep_rotate (a0 + 1) [true] [false, true] [true, false] rfl (R)]
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h3 : steps ((a0 + 1) * 2) ⟨cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), rep (a0 + 1) [true, false] (cons true (R)), .E⟩ = some ⟨rep (a0 + 1) [true, false] (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons true (R), .E⟩ :=
    cross_r trans c3 (a0 + 1) (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))) (cons true (R))
  have h4 : steps 1 ⟨rep (a0 + 1) [true, false] (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons true (R), .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- Kind 8 (988628 times to step 1e74, first at step 2.74e+05; segments E0 gC C1 op gE E1): `L 0 0 1 1 0 (01)^m0+1 1 (01)^a0+1 E> 0 R` becomes `L 0 0 1 1 0 (01)^m0 0 0 1 (01)^a0+1 0 D> R`. -/
theorem kind8 (a0 m0 : Nat) (L R : Tape) :
    steps (4 * a0 + 9) ⟨rep (a0 + 1) [true, false] (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons false (R), .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))), R, .D⟩ := by
  have hn : (a0 + 1) * 2 + (4 + (0 + ((a0 + 1) * 2 + (1)))) = 4 * a0 + 9 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 1) * 2) ⟨rep (a0 + 1) [true, false] (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons false (R), .E⟩ = some ⟨cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 1) (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))) (R)
  have h1 : steps 4 ⟨cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (rep (a0 + 1) [false, true] (R)), .E⟩ := rfl
  have h2 : steps 0 ⟨cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), rep (a0 + 1) [true, false] (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (a0 + 1) [false, true] (R)) = rep (a0 + 1) [true, false] (cons true (R)) from
      rep_rotate (a0 + 1) [true] [false, true] [true, false] rfl (R)]
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h3 : steps ((a0 + 1) * 2) ⟨cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), rep (a0 + 1) [true, false] (cons true (R)), .E⟩ = some ⟨rep (a0 + 1) [true, false] (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons true (R), .E⟩ :=
    cross_r trans c3 (a0 + 1) (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))) (cons true (R))
  have h4 : steps 1 ⟨rep (a0 + 1) [true, false] (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons true (R), .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- Kind 9 (269695 times to step 1e74, first at step 2.75e+05; segments E0 gC C0 D0 E1 D1 A0 B1 F0 E1; E0 gC C0 D0 E1 D1 A0 B1 F0 gE E1): `L 0 0 (01)^a0+2 E> 0 R` becomes `L 1 0 0 1 1 0 (01)^a0 0 D> R`. -/
theorem kind9 (a0 : Nat) (L R : Tape) :
    steps (4 * a0 + 13) ⟨rep (a0 + 2) [true, false] (cons false (cons false (L))), cons false (R), .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (L)))))))), R, .D⟩ := by
  have hn : (a0 + 2) * 2 + (8 + (0 + ((a0) * 2 + (1)))) = 4 * a0 + 13 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 2) * 2) ⟨rep (a0 + 2) [true, false] (cons false (cons false (L))), cons false (R), .E⟩ = some ⟨cons false (cons false (L)), cons false (rep (a0 + 2) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 2) (cons false (cons false (L))) (R)
  have h1 : steps 8 ⟨cons false (cons false (L)), cons false (rep (a0 + 2) [false, true] (R)), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (L)))))), cons true (rep (a0) [false, true] (R)), .E⟩ := rfl
  have h2 : steps 0 ⟨cons false (cons true (cons true (cons false (cons false (cons true (L)))))), cons true (rep (a0) [false, true] (R)), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (L)))))), rep (a0) [true, false] (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (a0) [false, true] (R)) = rep (a0) [true, false] (cons true (R)) from
      rep_rotate (a0) [true] [false, true] [true, false] rfl (R)]
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h3 : steps ((a0) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (L)))))), rep (a0) [true, false] (cons true (R)), .E⟩ = some ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (L))))))), cons true (R), .E⟩ :=
    cross_r trans c3 (a0) (cons false (cons true (cons true (cons false (cons false (cons true (L))))))) (cons true (R))
  have h4 : steps 1 ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (L))))))), cons true (R), .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (L)))))))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- Kind 10 (134973 times to step 1e74, first at step 2.75e+05; segments E0 C1 gE E1): `L 1 1 E> 0 R` becomes `L 0 1 0 D> R`. -/
theorem kind10 (L R : Tape) :
    steps (5) ⟨cons true (cons true (L)), cons false (R), .E⟩ = some ⟨cons false (cons true (cons false (L))), R, .D⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨cons true (cons true (L)), cons false (R), .E⟩ = some ⟨cons false (cons true (cons false (L))), R, .D⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Kind 11 (271 times to step 1e74, first at step 2.75e+05; segments F0): `L 1 F> 0^inf` becomes `L 1 0 E> 0^inf`. -/
theorem kind11 (L : Tape) :
    steps (1) ⟨cons true (L), blank, .F⟩ = some ⟨cons false (cons true (L)), blank, .E⟩ := by
  have hn : 1 = 1 := by omega
  have h0 : steps 1 ⟨cons true (L), blank, .F⟩ = some ⟨cons false (cons true (L)), blank, .E⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Kind 12 (223 times to step 1e74, first at step 2.75e+05; segments E0 [C0 D1 A1]* C0 D0 gE): `L 0 (01)^1 1 0 E> 0^inf` becomes `L E> 0 0 1 0 1 1 0^inf`. -/
theorem kind12 (L : Tape) :
    steps (15) ⟨cons false (cons true (rep (1) [true, false] (cons false (L)))), blank, .E⟩ = some ⟨L, cons false (cons false (cons true (cons false (cons true (cons true (blank)))))), .E⟩ := by
  have hn : 15 = 15 := by omega
  have h0 : steps 15 ⟨cons false (cons true (rep (1) [true, false] (cons false (L)))), blank, .E⟩ = some ⟨L, cons false (cons false (cons true (cons false (cons true (cons true (blank)))))), .E⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Kind 13 (223 times to step 1e74, first at step 2.75e+05; segments D1 A0 B0 A1 C0 D0 gE E1 D0): `L 0 D> 1 0^inf` becomes `L 1 0 1 0 1 E> 0^inf`. -/
theorem kind13 (L : Tape) :
    steps (10) ⟨cons false (L), cons true (blank), .D⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (L))))), blank, .E⟩ := by
  have hn : 10 = 10 := by omega
  have h0 : steps 10 ⟨cons false (L), cons true (blank), .D⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (L))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Kind 14 (1224 times to step 1e74, first at step 2.79e+05; segments E0 gC C0 D1 A1 C0 D0 gE E1): `L (01)^a2+1 0 (01)^a0+1 E> 0 R` becomes `L (01)^a2 1 0 1 (01)^a0+1 0 D> R`. -/
theorem kind14 (a0 a2 : Nat) (L R : Tape) :
    steps (4 * a0 + 13) ⟨rep (a0 + 1) [true, false] (cons false (rep (a2 + 1) [true, false] (L))), cons false (R), .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons true (cons false (cons true (rep (a2) [true, false] (L)))))), R, .D⟩ := by
  have hn : (a0 + 1) * 2 + (8 + (0 + ((a0 + 1) * 2 + (1)))) = 4 * a0 + 13 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 1) * 2) ⟨rep (a0 + 1) [true, false] (cons false (rep (a2 + 1) [true, false] (L))), cons false (R), .E⟩ = some ⟨cons false (rep (a2 + 1) [true, false] (L)), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 1) (cons false (rep (a2 + 1) [true, false] (L))) (R)
  have h1 : steps 8 ⟨cons false (rep (a2 + 1) [true, false] (L)), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons true (cons false (cons true (rep (a2) [true, false] (L)))), cons true (rep (a0 + 1) [false, true] (R)), .E⟩ := rfl
  have h2 : steps 0 ⟨cons true (cons false (cons true (rep (a2) [true, false] (L)))), cons true (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons true (cons false (cons true (rep (a2) [true, false] (L)))), rep (a0 + 1) [true, false] (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (a0 + 1) [false, true] (R)) = rep (a0 + 1) [true, false] (cons true (R)) from
      rep_rotate (a0 + 1) [true] [false, true] [true, false] rfl (R)]
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h3 : steps ((a0 + 1) * 2) ⟨cons true (cons false (cons true (rep (a2) [true, false] (L)))), rep (a0 + 1) [true, false] (cons true (R)), .E⟩ = some ⟨rep (a0 + 1) [true, false] (cons true (cons false (cons true (rep (a2) [true, false] (L))))), cons true (R), .E⟩ :=
    cross_r trans c3 (a0 + 1) (cons true (cons false (cons true (rep (a2) [true, false] (L))))) (cons true (R))
  have h4 : steps 1 ⟨rep (a0 + 1) [true, false] (cons true (cons false (cons true (rep (a2) [true, false] (L))))), cons true (R), .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons true (cons false (cons true (rep (a2) [true, false] (L)))))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- Kind 15 (135984 times to step 1e74, first at step 2.8e+05; segments E0 gC C1 gE E1): `L (01)^a2+1 1 (01)^a0+1 E> 0 R` becomes `L (01)^a2 0 0 1 (01)^a0+1 0 D> R`. -/
theorem kind15 (a0 a2 : Nat) (L R : Tape) :
    steps (4 * a0 + 9) ⟨rep (a0 + 1) [true, false] (cons true (rep (a2 + 1) [true, false] (L))), cons false (R), .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons true (cons false (cons false (rep (a2) [true, false] (L)))))), R, .D⟩ := by
  have hn : (a0 + 1) * 2 + (4 + (0 + ((a0 + 1) * 2 + (1)))) = 4 * a0 + 9 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 1) * 2) ⟨rep (a0 + 1) [true, false] (cons true (rep (a2 + 1) [true, false] (L))), cons false (R), .E⟩ = some ⟨cons true (rep (a2 + 1) [true, false] (L)), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 1) (cons true (rep (a2 + 1) [true, false] (L))) (R)
  have h1 : steps 4 ⟨cons true (rep (a2 + 1) [true, false] (L)), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons true (cons false (cons false (rep (a2) [true, false] (L)))), cons true (rep (a0 + 1) [false, true] (R)), .E⟩ := rfl
  have h2 : steps 0 ⟨cons true (cons false (cons false (rep (a2) [true, false] (L)))), cons true (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons true (cons false (cons false (rep (a2) [true, false] (L)))), rep (a0 + 1) [true, false] (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (a0 + 1) [false, true] (R)) = rep (a0 + 1) [true, false] (cons true (R)) from
      rep_rotate (a0 + 1) [true] [false, true] [true, false] rfl (R)]
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h3 : steps ((a0 + 1) * 2) ⟨cons true (cons false (cons false (rep (a2) [true, false] (L)))), rep (a0 + 1) [true, false] (cons true (R)), .E⟩ = some ⟨rep (a0 + 1) [true, false] (cons true (cons false (cons false (rep (a2) [true, false] (L))))), cons true (R), .E⟩ :=
    cross_r trans c3 (a0 + 1) (cons true (cons false (cons false (rep (a2) [true, false] (L))))) (cons true (R))
  have h4 : steps 1 ⟨rep (a0 + 1) [true, false] (cons true (cons false (cons false (rep (a2) [true, false] (L))))), cons true (R), .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons true (cons false (cons false (rep (a2) [true, false] (L)))))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- Kind 16 (1 time to step 1e74, first at step 6.82e+05; segments E0 gC C0 D1 A1 C0 op D1 A1 C0 D0 gE E0 gC C1 gE E1 D1 A0 B1 F0 gE E1): `L 0 0 1 1 0 (01)^1 1 0 (01)^a0+2 E> 0 R` becomes `L 0 0 0 1 0 1 0 1 0 0 1 1 0 (01)^a0 0 D> R`. -/
theorem kind16 (a0 : Nat) (L R : Tape) :
    steps (4 * a0 + 33) ⟨rep (a0 + 2) [true, false] (cons false (cons true (rep (1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons false (R), .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (L))))))))))))))), R, .D⟩ := by
  have hn : (a0 + 2) * 2 + (28 + (0 + ((a0) * 2 + (1)))) = 4 * a0 + 33 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 2) * 2) ⟨rep (a0 + 2) [true, false] (cons false (cons true (rep (1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons false (R), .E⟩ = some ⟨cons false (cons true (rep (1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons false (rep (a0 + 2) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 2) (cons false (cons true (rep (1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) (R)
  have h1 : steps 28 ⟨cons false (cons true (rep (1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons false (rep (a0 + 2) [false, true] (R)), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (L))))))))))))), cons true (rep (a0) [false, true] (R)), .E⟩ := rfl
  have h2 : steps 0 ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (L))))))))))))), cons true (rep (a0) [false, true] (R)), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (L))))))))))))), rep (a0) [true, false] (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (a0) [false, true] (R)) = rep (a0) [true, false] (cons true (R)) from
      rep_rotate (a0) [true] [false, true] [true, false] rfl (R)]
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h3 : steps ((a0) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (L))))))))))))), rep (a0) [true, false] (cons true (R)), .E⟩ = some ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (L)))))))))))))), cons true (R), .E⟩ :=
    cross_r trans c3 (a0) (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (L)))))))))))))) (cons true (R))
  have h4 : steps 1 ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (L)))))))))))))), cons true (R), .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (L))))))))))))))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- Kind 17 (27 times to step 1e74, first at step 1.01e+06; segments E0 [C0 D1 A1]* C0 D0 gE E0 gC C0 op D1 A1 C0 D0 gE E1 D1 A0 B0 A1 C0 D0 gE E1 D0): `L 0 0 1 1 0 (01)^m0+1 0 (01)^a4+1 0 (01)^1 1 0 E> 0^inf` becomes `L 0 0 1 1 0 (01)^m0 1 0 1 0 (10)^a4+1 1 0 1 1 0 1 0 1 E> 0^inf`. -/
theorem kind17 (a4 m0 : Nat) (L : Tape) :
    steps (4 * a4 + 42) ⟨cons false (cons true (rep (1) [true, false] (cons false (rep (a4 + 1) [true, false] (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))), blank, .E⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))))))))))), blank, .E⟩ := by
  have hn : 14 + (0 + ((a4 + 1) * 2 + (10 + (0 + ((a4 + 1) * 2 + (14)))))) = 4 * a4 + 42 := by omega
  have h0 : steps 14 ⟨cons false (cons true (rep (1) [true, false] (cons false (rep (a4 + 1) [true, false] (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))), blank, .E⟩ = some ⟨cons false (rep (a4 + 1) [true, false] (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (a4 + 1) [true, false] (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ = some ⟨rep (a4 + 1) [false, true] (cons false (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a4 + 1) [true, false] (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) = rep (a4 + 1) [false, true] (cons false (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) from
      rep_rotate (a4 + 1) [false] [true, false] [false, true] rfl (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((a4 + 1) * 2) ⟨rep (a4 + 1) [false, true] (cons false (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ = some ⟨cons false (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons true (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .C⟩ :=
    cross_l trans c2 (a4 + 1) (cons false (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) (cons true (cons false (cons true (cons true (blank)))))
  have h3 : steps 10 ⟨cons false (cons false (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons true (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .C⟩ = some ⟨cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons false (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .D⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons false (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .D⟩ = some ⟨cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (cons true (blank)))))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))) = rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (cons true (blank)))))) from
      rep_rotate (a4 + 1) [false] [true, false] [false, true] rfl (cons true (cons false (cons true (cons true (blank)))))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have h5 : steps ((a4 + 1) * 2) ⟨cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (cons true (blank)))))), .D⟩ = some ⟨rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))), cons false (cons true (cons false (cons true (cons true (blank))))), .D⟩ :=
    cross_r trans c5 (a4 + 1) (cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))) (cons false (cons true (cons false (cons true (cons true (blank))))))
  have h6 : steps 14 ⟨rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))), cons false (cons true (cons false (cons true (cons true (blank))))), .D⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))))))))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- Kind 18 (376 times to step 1e74, first at step 1.01e+06; segments E0 gC C0 D1 A1 C0 D0 gE E1 D0): `L (01)^a2+1 0 (01)^a0+1 E> 0^inf` becomes `L (01)^a2 1 0 1 0 (10)^a0 1 0 1 E> 0^inf`. -/
theorem kind18 (a0 a2 : Nat) (L : Tape) :
    steps (4 * a0 + 14) ⟨rep (a0 + 1) [true, false] (cons false (rep (a2 + 1) [true, false] (L))), blank, .E⟩ = some ⟨cons true (cons false (cons true (rep (a0) [false, true] (cons false (cons true (cons false (cons true (rep (a2) [true, false] (L))))))))), blank, .E⟩ := by
  have hn : 1 + (0 + ((a0) * 2 + (10 + (0 + ((a0) * 2 + (3)))))) = 4 * a0 + 14 := by omega
  have h0 : steps 1 ⟨rep (a0 + 1) [true, false] (cons false (rep (a2 + 1) [true, false] (L))), blank, .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (rep (a2 + 1) [true, false] (L)))), cons true (cons true (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (a0) [true, false] (cons false (rep (a2 + 1) [true, false] (L)))), cons true (cons true (blank)), .C⟩ = some ⟨rep (a0) [false, true] (cons false (cons false (rep (a2 + 1) [true, false] (L)))), cons true (cons true (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a0) [true, false] (cons false (rep (a2 + 1) [true, false] (L)))) = rep (a0) [false, true] (cons false (cons false (rep (a2 + 1) [true, false] (L)))) from
      rep_rotate (a0) [false] [true, false] [false, true] rfl (cons false (rep (a2 + 1) [true, false] (L)))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((a0) * 2) ⟨rep (a0) [false, true] (cons false (cons false (rep (a2 + 1) [true, false] (L)))), cons true (cons true (blank)), .C⟩ = some ⟨cons false (cons false (rep (a2 + 1) [true, false] (L))), cons true (rep (a0) [true, false] (cons true (blank))), .C⟩ :=
    cross_l trans c2 (a0) (cons false (cons false (rep (a2 + 1) [true, false] (L)))) (cons true (blank))
  have h3 : steps 10 ⟨cons false (cons false (rep (a2 + 1) [true, false] (L))), cons true (rep (a0) [true, false] (cons true (blank))), .C⟩ = some ⟨cons false (cons true (cons false (cons true (rep (a2) [true, false] (L))))), cons false (rep (a0) [true, false] (cons true (blank))), .D⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons true (cons false (cons true (rep (a2) [true, false] (L))))), cons false (rep (a0) [true, false] (cons true (blank))), .D⟩ = some ⟨cons false (cons true (cons false (cons true (rep (a2) [true, false] (L))))), rep (a0) [false, true] (cons false (cons true (blank))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (a0) [true, false] (cons true (blank))) = rep (a0) [false, true] (cons false (cons true (blank))) from
      rep_rotate (a0) [false] [true, false] [false, true] rfl (cons true (blank))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have h5 : steps ((a0) * 2) ⟨cons false (cons true (cons false (cons true (rep (a2) [true, false] (L))))), rep (a0) [false, true] (cons false (cons true (blank))), .D⟩ = some ⟨rep (a0) [false, true] (cons false (cons true (cons false (cons true (rep (a2) [true, false] (L)))))), cons false (cons true (blank)), .D⟩ :=
    cross_r trans c5 (a0) (cons false (cons true (cons false (cons true (rep (a2) [true, false] (L)))))) (cons false (cons true (blank)))
  have h6 : steps 3 ⟨rep (a0) [false, true] (cons false (cons true (cons false (cons true (rep (a2) [true, false] (L)))))), cons false (cons true (blank)), .D⟩ = some ⟨cons true (cons false (cons true (rep (a0) [false, true] (cons false (cons true (cons false (cons true (rep (a2) [true, false] (L))))))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- Kind 19 (24 times to step 1e74, first at step 1.13e+06; segments E0 gC C0 D1 A1 C0 op D1 A1 C0 D0 gE E0 gC C1 gE E1 D1 A0 B1 F0 gE E1 D0): `L 0 0 1 1 0 (01)^m0+2 1 0 (01)^a0+2 E> 0^inf` becomes `L 0 0 1 1 0 (01)^m0 0 0 1 0 1 0 0 1 1 0 (01)^a0 0 1 E> 0^inf`. -/
theorem kind19 (a0 m0 : Nat) (L : Tape) :
    steps (4 * a0 + 30) ⟨rep (a0 + 2) [true, false] (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), blank, .E⟩ = some ⟨cons true (cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))))))))))), blank, .E⟩ := by
  have hn : 1 + (0 + ((a0 + 1) * 2 + (25 + ((a0) * 2 + (2))))) = 4 * a0 + 30 := by omega
  have h0 : steps 1 ⟨rep (a0 + 2) [true, false] (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), blank, .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons true (cons true (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (a0 + 1) [true, false] (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons true (cons true (blank)), .C⟩ = some ⟨rep (a0 + 1) [false, true] (cons false (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons true (cons true (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a0 + 1) [true, false] (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))) = rep (a0 + 1) [false, true] (cons false (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))) from
      rep_rotate (a0 + 1) [false] [true, false] [false, true] rfl (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((a0 + 1) * 2) ⟨rep (a0 + 1) [false, true] (cons false (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons true (cons true (blank)), .C⟩ = some ⟨cons false (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (rep (a0 + 1) [true, false] (cons true (blank))), .C⟩ :=
    cross_l trans c2 (a0 + 1) (cons false (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))) (cons true (blank))
  have h3 : steps 25 ⟨cons false (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (rep (a0 + 1) [true, false] (cons true (blank))), .C⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))))))), rep (a0) [true, false] (cons true (blank)), .E⟩ := rfl
  have c4 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h4 : steps ((a0) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))))))), rep (a0) [true, false] (cons true (blank)), .E⟩ = some ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))))))))), cons true (blank), .E⟩ :=
    cross_r trans c4 (a0) (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))))))))) (cons true (blank))
  have h5 : steps 2 ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))))))))), cons true (blank), .E⟩ = some ⟨cons true (cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))))))))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

/-- Kind 20 (50 times to step 1e74, first at step 2.51e+07; segments E0 C1 gE E1): `L (01)^a1+1 1 E> 0 R` becomes `L (01)^a1 0 0 1 0 D> R`. -/
theorem kind20 (a1 : Nat) (L R : Tape) :
    steps (5) ⟨cons true (rep (a1 + 1) [true, false] (L)), cons false (R), .E⟩ = some ⟨cons false (cons true (cons false (cons false (rep (a1) [true, false] (L))))), R, .D⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨cons true (rep (a1 + 1) [true, false] (L)), cons false (R), .E⟩ = some ⟨cons false (cons true (cons false (cons false (rep (a1) [true, false] (L))))), R, .D⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Kind 21 (2 times to step 1e74, first at step 3.2e+07; segments E0 gC [C0 D1 A1]* C0 D0 gE): `L 0 (01)^1 1 1 0 (01)^a0+1 E> 0 R` becomes `L E> 0 0 1 0 1 0 1 (01)^a0+1 R`. -/
theorem kind21 (a0 : Nat) (L R : Tape) :
    steps (2 * a0 + 20) ⟨rep (a0 + 1) [true, false] (cons false (cons true (cons true (rep (1) [true, false] (cons false (L)))))), cons false (R), .E⟩ = some ⟨L, cons false (cons false (cons true (cons false (cons true (cons false (cons true (rep (a0 + 1) [false, true] (R)))))))), .E⟩ := by
  have hn : (a0 + 1) * 2 + (18) = 2 * a0 + 20 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 1) * 2) ⟨rep (a0 + 1) [true, false] (cons false (cons true (cons true (rep (1) [true, false] (cons false (L)))))), cons false (R), .E⟩ = some ⟨cons false (cons true (cons true (rep (1) [true, false] (cons false (L))))), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 1) (cons false (cons true (cons true (rep (1) [true, false] (cons false (L)))))) (R)
  have h1 : steps 18 ⟨cons false (cons true (cons true (rep (1) [true, false] (cons false (L))))), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨L, cons false (cons false (cons true (cons false (cons true (cons false (cons true (rep (a0 + 1) [false, true] (R)))))))), .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (h1))

/-- Kind 22 (482 times to step 1e74, first at step 3.2e+07; segments E0 C1 E0 C0 D0 E1 D1 A0 B1): `0^inf 1 E> 0 R` becomes `0^inf 1 0 0 1 1 F> R`. -/
theorem kind22 (R : Tape) :
    steps (9) ⟨cons true (blank), cons false (R), .E⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (blank))))), R, .F⟩ := by
  have hn : 9 = 9 := by omega
  have h0 : steps 9 ⟨cons true (blank), cons false (R), .E⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (blank))))), R, .F⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Kind 23 (2 times to step 1e74, first at step 3.2e+07; segments D0 gE E1): `L 0 D> 0 (10)^b1+1 1 R` becomes `L 0 (10)^b1+1 1 0 D> R`. -/
theorem kind23 (b1 : Nat) (L R : Tape) :
    steps (2 * b1 + 4) ⟨cons false (L), cons false (rep (b1 + 1) [true, false] (cons true (R))), .D⟩ = some ⟨cons false (cons true (rep (b1 + 1) [false, true] (cons false (L)))), R, .D⟩ := by
  have hn : 0 + ((b1 + 1) * 2 + (2)) = 2 * b1 + 4 := by omega
  have h0 : steps 0 ⟨cons false (L), cons false (rep (b1 + 1) [true, false] (cons true (R))), .D⟩ = some ⟨cons false (L), rep (b1 + 1) [false, true] (cons false (cons true (R))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (b1 + 1) [true, false] (cons true (R))) = rep (b1 + 1) [false, true] (cons false (cons true (R))) from
      rep_rotate (b1 + 1) [false] [true, false] [false, true] rfl (cons true (R))]
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have h1 : steps ((b1 + 1) * 2) ⟨cons false (L), rep (b1 + 1) [false, true] (cons false (cons true (R))), .D⟩ = some ⟨rep (b1 + 1) [false, true] (cons false (L)), cons false (cons true (R)), .D⟩ :=
    cross_r trans c1 (b1 + 1) (cons false (L)) (cons false (cons true (R)))
  have h2 : steps 2 ⟨rep (b1 + 1) [false, true] (cons false (L)), cons false (cons true (R)), .D⟩ = some ⟨cons false (cons true (rep (b1 + 1) [false, true] (cons false (L)))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- Kind 24 (1 time to step 1e74, first at step 1.9e+08; segments E0 [C0 D1 A1]* C0 D0 gE E0 gC C0 D0 E1 D1 A0 B1 F0 gE E1 D1 A0 B0 A1 C0 D0 gE E1 D0): `L 0 0 (01)^a4+1 0 (01)^1 1 0 E> 0^inf` becomes `L 1 0 0 1 1 0 (01)^a4 0 1 1 0 1 0 1 E> 0^inf`. -/
theorem kind24 (a4 : Nat) (L : Tape) :
    steps (4 * a4 + 38) ⟨cons false (cons true (rep (1) [true, false] (cons false (rep (a4 + 1) [true, false] (cons false (cons false (L))))))), blank, .E⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (a4) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (L)))))))))))))), blank, .E⟩ := by
  have hn : 14 + (0 + ((a4 + 1) * 2 + (9 + ((a4) * 2 + (13))))) = 4 * a4 + 38 := by omega
  have h0 : steps 14 ⟨cons false (cons true (rep (1) [true, false] (cons false (rep (a4 + 1) [true, false] (cons false (cons false (L))))))), blank, .E⟩ = some ⟨cons false (rep (a4 + 1) [true, false] (cons false (cons false (L)))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (a4 + 1) [true, false] (cons false (cons false (L)))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ = some ⟨rep (a4 + 1) [false, true] (cons false (cons false (cons false (L)))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a4 + 1) [true, false] (cons false (cons false (L)))) = rep (a4 + 1) [false, true] (cons false (cons false (cons false (L)))) from
      rep_rotate (a4 + 1) [false] [true, false] [false, true] rfl (cons false (cons false (L)))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((a4 + 1) * 2) ⟨rep (a4 + 1) [false, true] (cons false (cons false (cons false (L)))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ = some ⟨cons false (cons false (cons false (L))), cons true (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .C⟩ :=
    cross_l trans c2 (a4 + 1) (cons false (cons false (cons false (L)))) (cons true (cons false (cons true (cons true (blank)))))
  have h3 : steps 9 ⟨cons false (cons false (cons false (L))), cons true (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .C⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (L)))))), rep (a4) [true, false] (cons true (cons false (cons true (cons true (blank))))), .E⟩ := rfl
  have c4 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h4 : steps ((a4) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (L)))))), rep (a4) [true, false] (cons true (cons false (cons true (cons true (blank))))), .E⟩ = some ⟨rep (a4) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (L))))))), cons true (cons false (cons true (cons true (blank)))), .E⟩ :=
    cross_r trans c4 (a4) (cons false (cons true (cons true (cons false (cons false (cons true (L))))))) (cons true (cons false (cons true (cons true (blank)))))
  have h5 : steps 13 ⟨rep (a4) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (L))))))), cons true (cons false (cons true (cons true (blank)))), .E⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (a4) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (L)))))))))))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

/-- Kind 25 (38 times to step 1e74, first at step 2.85e+08; segments E0 gC C0 D1 A1 C0 op D1 A1 C0 D0 gE E0 gC C1 gE E1 D1 A0 B1 F0 gE E1): `L 0 0 1 1 0 (01)^m0+2 1 0 (01)^a0+2 E> 0 R` becomes `L 0 0 1 1 0 (01)^m0 0 0 1 0 1 0 0 1 1 0 (01)^a0 0 D> R`. -/
theorem kind25 (a0 m0 : Nat) (L R : Tape) :
    steps (4 * a0 + 29) ⟨rep (a0 + 2) [true, false] (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons false (R), .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))))))))), R, .D⟩ := by
  have hn : (a0 + 2) * 2 + (24 + (0 + ((a0) * 2 + (1)))) = 4 * a0 + 29 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 2) * 2) ⟨rep (a0 + 2) [true, false] (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons false (R), .E⟩ = some ⟨cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons false (rep (a0 + 2) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 2) (cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) (R)
  have h1 : steps 24 ⟨cons false (cons true (rep (m0 + 2) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons false (rep (a0 + 2) [false, true] (R)), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))))))), cons true (rep (a0) [false, true] (R)), .E⟩ := rfl
  have h2 : steps 0 ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))))))), cons true (rep (a0) [false, true] (R)), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))))))), rep (a0) [true, false] (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (a0) [false, true] (R)) = rep (a0) [true, false] (cons true (R)) from
      rep_rotate (a0) [true] [false, true] [true, false] rfl (R)]
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h3 : steps ((a0) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))))))), rep (a0) [true, false] (cons true (R)), .E⟩ = some ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))))))))), cons true (R), .E⟩ :=
    cross_r trans c3 (a0) (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))))))))) (cons true (R))
  have h4 : steps 1 ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))))))))), cons true (R), .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))))))))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- Kind 26 (23 times to step 1e74, first at step 4.07e+08; segments E0 gC C1 gE E1): `L 1 1 (01)^a0+1 E> 0 R` becomes `L 0 1 (01)^a0+1 0 D> R`. -/
theorem kind26 (a0 : Nat) (L R : Tape) :
    steps (4 * a0 + 9) ⟨rep (a0 + 1) [true, false] (cons true (cons true (L))), cons false (R), .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons true (cons false (L)))), R, .D⟩ := by
  have hn : (a0 + 1) * 2 + (4 + (0 + ((a0 + 1) * 2 + (1)))) = 4 * a0 + 9 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 1) * 2) ⟨rep (a0 + 1) [true, false] (cons true (cons true (L))), cons false (R), .E⟩ = some ⟨cons true (cons true (L)), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 1) (cons true (cons true (L))) (R)
  have h1 : steps 4 ⟨cons true (cons true (L)), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons true (cons false (L)), cons true (rep (a0 + 1) [false, true] (R)), .E⟩ := rfl
  have h2 : steps 0 ⟨cons true (cons false (L)), cons true (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons true (cons false (L)), rep (a0 + 1) [true, false] (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (a0 + 1) [false, true] (R)) = rep (a0 + 1) [true, false] (cons true (R)) from
      rep_rotate (a0 + 1) [true] [false, true] [true, false] rfl (R)]
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h3 : steps ((a0 + 1) * 2) ⟨cons true (cons false (L)), rep (a0 + 1) [true, false] (cons true (R)), .E⟩ = some ⟨rep (a0 + 1) [true, false] (cons true (cons false (L))), cons true (R), .E⟩ :=
    cross_r trans c3 (a0 + 1) (cons true (cons false (L))) (cons true (R))
  have h4 : steps 1 ⟨rep (a0 + 1) [true, false] (cons true (cons false (L))), cons true (R), .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons true (cons false (L)))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- Kind 27 (15 times to step 1e74, first at step 1.79e+09; segments E0 [C0 D1 A1]* C0 D0 gE E0 gC C1 op gE E1 D1 A0 B0 A1 C0 D0 gE E1 D0): `L 0 0 1 1 0 (01)^m0+1 1 (01)^a4+1 0 (01)^1 1 0 E> 0^inf` becomes `L 0 0 1 1 0 (01)^m0 0 0 1 0 (10)^a4+1 1 0 1 1 0 1 0 1 E> 0^inf`. -/
theorem kind27 (a4 m0 : Nat) (L : Tape) :
    steps (4 * a4 + 38) ⟨cons false (cons true (rep (1) [true, false] (cons false (rep (a4 + 1) [true, false] (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))), blank, .E⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))))))))))), blank, .E⟩ := by
  have hn : 14 + (0 + ((a4 + 1) * 2 + (6 + (0 + ((a4 + 1) * 2 + (14)))))) = 4 * a4 + 38 := by omega
  have h0 : steps 14 ⟨cons false (cons true (rep (1) [true, false] (cons false (rep (a4 + 1) [true, false] (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))))), blank, .E⟩ = some ⟨cons false (rep (a4 + 1) [true, false] (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (a4 + 1) [true, false] (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ = some ⟨rep (a4 + 1) [false, true] (cons false (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a4 + 1) [true, false] (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) = rep (a4 + 1) [false, true] (cons false (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) from
      rep_rotate (a4 + 1) [false] [true, false] [false, true] rfl (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((a4 + 1) * 2) ⟨rep (a4 + 1) [false, true] (cons false (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ = some ⟨cons false (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons true (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .C⟩ :=
    cross_l trans c2 (a4 + 1) (cons false (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))) (cons true (cons false (cons true (cons true (blank)))))
  have h3 : steps 6 ⟨cons false (cons true (rep (m0 + 1) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))), cons true (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons false (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .D⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), cons false (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .D⟩ = some ⟨cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (cons true (blank)))))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))) = rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (cons true (blank)))))) from
      rep_rotate (a4 + 1) [false] [true, false] [false, true] rfl (cons true (cons false (cons true (cons true (blank)))))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have h5 : steps ((a4 + 1) * 2) ⟨cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L)))))))))), rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (cons true (blank)))))), .D⟩ = some ⟨rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))), cons false (cons true (cons false (cons true (cons true (blank))))), .D⟩ :=
    cross_r trans c5 (a4 + 1) (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))) (cons false (cons true (cons false (cons true (cons true (blank))))))
  have h6 : steps 14 ⟨rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))), cons false (cons true (cons false (cons true (cons true (blank))))), .D⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons false (rep (m0) [true, false] (cons false (cons true (cons true (cons false (cons false (L))))))))))))))))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- Kind 28 (3 times to step 1e74, first at step 1.79e+09; segments E0 gC C1 gE E1 D0): `L 1 1 (01)^a0+1 E> 0^inf` becomes `L 0 1 0 (10)^a0 1 0 1 E> 0^inf`. -/
theorem kind28 (a0 : Nat) (L : Tape) :
    steps (4 * a0 + 10) ⟨rep (a0 + 1) [true, false] (cons true (cons true (L))), blank, .E⟩ = some ⟨cons true (cons false (cons true (rep (a0) [false, true] (cons false (cons true (cons false (L))))))), blank, .E⟩ := by
  have hn : 1 + (0 + ((a0) * 2 + (6 + (0 + ((a0) * 2 + (3)))))) = 4 * a0 + 10 := by omega
  have h0 : steps 1 ⟨rep (a0 + 1) [true, false] (cons true (cons true (L))), blank, .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons true (cons true (L)))), cons true (cons true (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (a0) [true, false] (cons true (cons true (L)))), cons true (cons true (blank)), .C⟩ = some ⟨rep (a0) [false, true] (cons false (cons true (cons true (L)))), cons true (cons true (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a0) [true, false] (cons true (cons true (L)))) = rep (a0) [false, true] (cons false (cons true (cons true (L)))) from
      rep_rotate (a0) [false] [true, false] [false, true] rfl (cons true (cons true (L)))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((a0) * 2) ⟨rep (a0) [false, true] (cons false (cons true (cons true (L)))), cons true (cons true (blank)), .C⟩ = some ⟨cons false (cons true (cons true (L))), cons true (rep (a0) [true, false] (cons true (blank))), .C⟩ :=
    cross_l trans c2 (a0) (cons false (cons true (cons true (L)))) (cons true (blank))
  have h3 : steps 6 ⟨cons false (cons true (cons true (L))), cons true (rep (a0) [true, false] (cons true (blank))), .C⟩ = some ⟨cons false (cons true (cons false (L))), cons false (rep (a0) [true, false] (cons true (blank))), .D⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons true (cons false (L))), cons false (rep (a0) [true, false] (cons true (blank))), .D⟩ = some ⟨cons false (cons true (cons false (L))), rep (a0) [false, true] (cons false (cons true (blank))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (a0) [true, false] (cons true (blank))) = rep (a0) [false, true] (cons false (cons true (blank))) from
      rep_rotate (a0) [false] [true, false] [false, true] rfl (cons true (blank))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have h5 : steps ((a0) * 2) ⟨cons false (cons true (cons false (L))), rep (a0) [false, true] (cons false (cons true (blank))), .D⟩ = some ⟨rep (a0) [false, true] (cons false (cons true (cons false (L)))), cons false (cons true (blank)), .D⟩ :=
    cross_r trans c5 (a0) (cons false (cons true (cons false (L)))) (cons false (cons true (blank)))
  have h6 : steps 3 ⟨rep (a0) [false, true] (cons false (cons true (cons false (L)))), cons false (cons true (blank)), .D⟩ = some ⟨cons true (cons false (cons true (rep (a0) [false, true] (cons false (cons true (cons false (L))))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- Kind 29 (7 times to step 1e74, first at step 1.79e+12; segments E0 gC C0 D1 A1 C0 D0 gE E1): `0^inf 1 0 (01)^a0+1 E> 0 R` becomes `0^inf 1 0 1 (01)^a0+1 0 D> R`. -/
theorem kind29 (a0 : Nat) (R : Tape) :
    steps (4 * a0 + 13) ⟨rep (a0 + 1) [true, false] (cons false (cons true (blank))), cons false (R), .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons true (cons false (cons true (blank))))), R, .D⟩ := by
  have hn : (a0 + 1) * 2 + (8 + (0 + ((a0 + 1) * 2 + (1)))) = 4 * a0 + 13 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 1) * 2) ⟨rep (a0 + 1) [true, false] (cons false (cons true (blank))), cons false (R), .E⟩ = some ⟨cons false (cons true (blank)), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 1) (cons false (cons true (blank))) (R)
  have h1 : steps 8 ⟨cons false (cons true (blank)), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons true (cons false (cons true (blank))), cons true (rep (a0 + 1) [false, true] (R)), .E⟩ := rfl
  have h2 : steps 0 ⟨cons true (cons false (cons true (blank))), cons true (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons true (cons false (cons true (blank))), rep (a0 + 1) [true, false] (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (a0 + 1) [false, true] (R)) = rep (a0 + 1) [true, false] (cons true (R)) from
      rep_rotate (a0 + 1) [true] [false, true] [true, false] rfl (R)]
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h3 : steps ((a0 + 1) * 2) ⟨cons true (cons false (cons true (blank))), rep (a0 + 1) [true, false] (cons true (R)), .E⟩ = some ⟨rep (a0 + 1) [true, false] (cons true (cons false (cons true (blank)))), cons true (R), .E⟩ :=
    cross_r trans c3 (a0 + 1) (cons true (cons false (cons true (blank)))) (cons true (R))
  have h4 : steps 1 ⟨rep (a0 + 1) [true, false] (cons true (cons false (cons true (blank)))), cons true (R), .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons true (cons false (cons true (blank))))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- Kind 30 (7 times to step 1e74, first at step 1.79e+12; segments E0 gC C1 E0 C0 D0 E1 D1 A0 B1 F0 gE E1): `0^inf 1 (01)^a0+1 E> 0 R` becomes `0^inf 1 0 0 1 1 0 (01)^a0 0 D> R`. -/
theorem kind30 (a0 : Nat) (R : Tape) :
    steps (4 * a0 + 13) ⟨rep (a0 + 1) [true, false] (cons true (blank)), cons false (R), .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (blank)))))))), R, .D⟩ := by
  have hn : (a0 + 1) * 2 + (10 + (0 + ((a0) * 2 + (1)))) = 4 * a0 + 13 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 1) * 2) ⟨rep (a0 + 1) [true, false] (cons true (blank)), cons false (R), .E⟩ = some ⟨cons true (blank), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 1) (cons true (blank)) (R)
  have h1 : steps 10 ⟨cons true (blank), cons false (rep (a0 + 1) [false, true] (R)), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (blank)))))), cons true (rep (a0) [false, true] (R)), .E⟩ := rfl
  have h2 : steps 0 ⟨cons false (cons true (cons true (cons false (cons false (cons true (blank)))))), cons true (rep (a0) [false, true] (R)), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (blank)))))), rep (a0) [true, false] (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (a0) [false, true] (R)) = rep (a0) [true, false] (cons true (R)) from
      rep_rotate (a0) [true] [false, true] [true, false] rfl (R)]
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h3 : steps ((a0) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (blank)))))), rep (a0) [true, false] (cons true (R)), .E⟩ = some ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (blank))))))), cons true (R), .E⟩ :=
    cross_r trans c3 (a0) (cons false (cons true (cons true (cons false (cons false (cons true (blank))))))) (cons true (R))
  have h4 : steps 1 ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (blank))))))), cons true (R), .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (blank)))))))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- Kind 31 (5 times to step 1e74, first at step 3.24e+13; segments E0 [C0 D1 A1]* C0 D0 gE E0 gC C0 D1 A1 C0 D0 gE E1 D1 A0 B0 A1 C0 D0 gE E1 D0): `L (01)^a6+1 0 (01)^a4+1 0 (01)^1 1 0 E> 0^inf` becomes `L (01)^a6 1 0 1 0 (10)^a4+1 1 0 1 1 0 1 0 1 E> 0^inf`. -/
theorem kind31 (a4 a6 : Nat) (L : Tape) :
    steps (4 * a4 + 42) ⟨cons false (cons true (rep (1) [true, false] (cons false (rep (a4 + 1) [true, false] (cons false (rep (a6 + 1) [true, false] (L))))))), blank, .E⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (rep (a6) [true, false] (L)))))))))))))), blank, .E⟩ := by
  have hn : 14 + (0 + ((a4 + 1) * 2 + (10 + (0 + ((a4 + 1) * 2 + (14)))))) = 4 * a4 + 42 := by omega
  have h0 : steps 14 ⟨cons false (cons true (rep (1) [true, false] (cons false (rep (a4 + 1) [true, false] (cons false (rep (a6 + 1) [true, false] (L))))))), blank, .E⟩ = some ⟨cons false (rep (a4 + 1) [true, false] (cons false (rep (a6 + 1) [true, false] (L)))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (a4 + 1) [true, false] (cons false (rep (a6 + 1) [true, false] (L)))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ = some ⟨rep (a4 + 1) [false, true] (cons false (cons false (rep (a6 + 1) [true, false] (L)))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a4 + 1) [true, false] (cons false (rep (a6 + 1) [true, false] (L)))) = rep (a4 + 1) [false, true] (cons false (cons false (rep (a6 + 1) [true, false] (L)))) from
      rep_rotate (a4 + 1) [false] [true, false] [false, true] rfl (cons false (rep (a6 + 1) [true, false] (L)))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((a4 + 1) * 2) ⟨rep (a4 + 1) [false, true] (cons false (cons false (rep (a6 + 1) [true, false] (L)))), cons true (cons true (cons false (cons true (cons true (blank))))), .C⟩ = some ⟨cons false (cons false (rep (a6 + 1) [true, false] (L))), cons true (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .C⟩ :=
    cross_l trans c2 (a4 + 1) (cons false (cons false (rep (a6 + 1) [true, false] (L)))) (cons true (cons false (cons true (cons true (blank)))))
  have h3 : steps 10 ⟨cons false (cons false (rep (a6 + 1) [true, false] (L))), cons true (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .C⟩ = some ⟨cons false (cons true (cons false (cons true (rep (a6) [true, false] (L))))), cons false (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .D⟩ := rfl
  have h4 : steps 0 ⟨cons false (cons true (cons false (cons true (rep (a6) [true, false] (L))))), cons false (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))), .D⟩ = some ⟨cons false (cons true (cons false (cons true (rep (a6) [true, false] (L))))), rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (cons true (blank)))))), .D⟩ := by
    simp only [steps_zero, show cons false (rep (a4 + 1) [true, false] (cons true (cons false (cons true (cons true (blank)))))) = rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (cons true (blank)))))) from
      rep_rotate (a4 + 1) [false] [true, false] [false, true] rfl (cons true (cons false (cons true (cons true (blank)))))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have h5 : steps ((a4 + 1) * 2) ⟨cons false (cons true (cons false (cons true (rep (a6) [true, false] (L))))), rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (cons true (blank)))))), .D⟩ = some ⟨rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (rep (a6) [true, false] (L)))))), cons false (cons true (cons false (cons true (cons true (blank))))), .D⟩ :=
    cross_r trans c5 (a4 + 1) (cons false (cons true (cons false (cons true (rep (a6) [true, false] (L)))))) (cons false (cons true (cons false (cons true (cons true (blank))))))
  have h6 : steps 14 ⟨rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (rep (a6) [true, false] (L)))))), cons false (cons true (cons false (cons true (cons true (blank))))), .D⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (rep (a4 + 1) [false, true] (cons false (cons true (cons false (cons true (rep (a6) [true, false] (L)))))))))))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- Kind 32 (5 times to step 1e74, first at step 7.32e+13; segments E0 gC [C0 D1 A1]* C0 D0 gE E0 gC C1 gE E1 D1 A0 B1 F0 gE E1 D0): `L (01)^a3+2 1 0 (01)^a0+2 E> 0^inf` becomes `L (01)^a3 0 0 1 0 1 0 0 1 1 0 (01)^a0 0 1 E> 0^inf`. -/
theorem kind32 (a0 a3 : Nat) (L : Tape) :
    steps (4 * a0 + 30) ⟨rep (a0 + 2) [true, false] (cons false (cons true (rep (a3 + 2) [true, false] (L)))), blank, .E⟩ = some ⟨cons true (cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L)))))))))))))), blank, .E⟩ := by
  have hn : 1 + (0 + ((a0 + 1) * 2 + (25 + ((a0) * 2 + (2))))) = 4 * a0 + 30 := by omega
  have h0 : steps 1 ⟨rep (a0 + 2) [true, false] (cons false (cons true (rep (a3 + 2) [true, false] (L)))), blank, .E⟩ = some ⟨cons false (rep (a0 + 1) [true, false] (cons false (cons true (rep (a3 + 2) [true, false] (L))))), cons true (cons true (blank)), .C⟩ := rfl
  have h1 : steps 0 ⟨cons false (rep (a0 + 1) [true, false] (cons false (cons true (rep (a3 + 2) [true, false] (L))))), cons true (cons true (blank)), .C⟩ = some ⟨rep (a0 + 1) [false, true] (cons false (cons false (cons true (rep (a3 + 2) [true, false] (L))))), cons true (cons true (blank)), .C⟩ := by
    simp only [steps_zero, show cons false (rep (a0 + 1) [true, false] (cons false (cons true (rep (a3 + 2) [true, false] (L))))) = rep (a0 + 1) [false, true] (cons false (cons false (cons true (rep (a3 + 2) [true, false] (L))))) from
      rep_rotate (a0 + 1) [false] [true, false] [false, true] rfl (cons false (cons true (rep (a3 + 2) [true, false] (L))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h2 : steps ((a0 + 1) * 2) ⟨rep (a0 + 1) [false, true] (cons false (cons false (cons true (rep (a3 + 2) [true, false] (L))))), cons true (cons true (blank)), .C⟩ = some ⟨cons false (cons false (cons true (rep (a3 + 2) [true, false] (L)))), cons true (rep (a0 + 1) [true, false] (cons true (blank))), .C⟩ :=
    cross_l trans c2 (a0 + 1) (cons false (cons false (cons true (rep (a3 + 2) [true, false] (L))))) (cons true (blank))
  have h3 : steps 25 ⟨cons false (cons false (cons true (rep (a3 + 2) [true, false] (L)))), cons true (rep (a0 + 1) [true, false] (cons true (blank))), .C⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L))))))))))), rep (a0) [true, false] (cons true (blank)), .E⟩ := rfl
  have c4 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h4 : steps ((a0) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L))))))))))), rep (a0) [true, false] (cons true (blank)), .E⟩ = some ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L)))))))))))), cons true (blank), .E⟩ :=
    cross_r trans c4 (a0) (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L)))))))))))) (cons true (blank))
  have h5 : steps 2 ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L)))))))))))), cons true (blank), .E⟩ = some ⟨cons true (cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L)))))))))))))), blank, .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

/-- Kind 33 (5 times to step 1e74, first at step 1.11e+16; segments E0 gC [C0 D1 A1]* C0 D0 gE E0 gC C1 gE E1 D1 A0 B1 F0 gE E1): `L (01)^a3+2 1 0 (01)^a0+2 E> 0 R` becomes `L (01)^a3 0 0 1 0 1 0 0 1 1 0 (01)^a0 0 D> R`. -/
theorem kind33 (a0 a3 : Nat) (L R : Tape) :
    steps (4 * a0 + 29) ⟨rep (a0 + 2) [true, false] (cons false (cons true (rep (a3 + 2) [true, false] (L)))), cons false (R), .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L))))))))))))), R, .D⟩ := by
  have hn : (a0 + 2) * 2 + (24 + (0 + ((a0) * 2 + (1)))) = 4 * a0 + 29 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 2) * 2) ⟨rep (a0 + 2) [true, false] (cons false (cons true (rep (a3 + 2) [true, false] (L)))), cons false (R), .E⟩ = some ⟨cons false (cons true (rep (a3 + 2) [true, false] (L))), cons false (rep (a0 + 2) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 2) (cons false (cons true (rep (a3 + 2) [true, false] (L)))) (R)
  have h1 : steps 24 ⟨cons false (cons true (rep (a3 + 2) [true, false] (L))), cons false (rep (a0 + 2) [false, true] (R)), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L))))))))))), cons true (rep (a0) [false, true] (R)), .E⟩ := rfl
  have h2 : steps 0 ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L))))))))))), cons true (rep (a0) [false, true] (R)), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L))))))))))), rep (a0) [true, false] (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (a0) [false, true] (R)) = rep (a0) [true, false] (cons true (R)) from
      rep_rotate (a0) [true] [false, true] [true, false] rfl (R)]
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h3 : steps ((a0) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L))))))))))), rep (a0) [true, false] (cons true (R)), .E⟩ = some ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L)))))))))))), cons true (R), .E⟩ :=
    cross_r trans c3 (a0) (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L)))))))))))) (cons true (R))
  have h4 : steps 1 ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L)))))))))))), cons true (R), .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (rep (a3) [true, false] (L))))))))))))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- Kind 34 (8 times to step 1e74, first at step 1.54e+20; segments E0 gC C0 D0 E1 D1 A0 B1 F0 gE E1): `0^inf (01)^a0+2 E> 0 R` becomes `0^inf 1 0 0 1 1 0 (01)^a0 0 D> R`. -/
theorem kind34 (a0 : Nat) (R : Tape) :
    steps (4 * a0 + 13) ⟨rep (a0 + 2) [true, false] (blank), cons false (R), .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (blank)))))))), R, .D⟩ := by
  have hn : (a0 + 2) * 2 + (8 + (0 + ((a0) * 2 + (1)))) = 4 * a0 + 13 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((a0 + 2) * 2) ⟨rep (a0 + 2) [true, false] (blank), cons false (R), .E⟩ = some ⟨blank, cons false (rep (a0 + 2) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (a0 + 2) (blank) (R)
  have h1 : steps 8 ⟨blank, cons false (rep (a0 + 2) [false, true] (R)), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (blank)))))), cons true (rep (a0) [false, true] (R)), .E⟩ := rfl
  have h2 : steps 0 ⟨cons false (cons true (cons true (cons false (cons false (cons true (blank)))))), cons true (rep (a0) [false, true] (R)), .E⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons true (blank)))))), rep (a0) [true, false] (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (a0) [false, true] (R)) = rep (a0) [true, false] (cons true (R)) from
      rep_rotate (a0) [true] [false, true] [true, false] rfl (R)]
  have c3 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ := fun _ _ => rfl
  have h3 : steps ((a0) * 2) ⟨cons false (cons true (cons true (cons false (cons false (cons true (blank)))))), rep (a0) [true, false] (cons true (R)), .E⟩ = some ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (blank))))))), cons true (R), .E⟩ :=
    cross_r trans c3 (a0) (cons false (cons true (cons true (cons false (cons false (cons true (blank))))))) (cons true (R))
  have h4 : steps 1 ⟨rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (blank))))))), cons true (R), .E⟩ = some ⟨cons false (rep (a0) [true, false] (cons false (cons true (cons true (cons false (cons false (cons true (blank)))))))), R, .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

end H71372
