import Machine

/-! # 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA: base rules of the macro engine

The rules of busycoq PR 82 that `Engine.lean` needs, for this table, and three rules of its own (`r_end`, `r_Z`, `r_ZJ`).  Proved for every count and every tape around them by `tools/py/bbtools/symtm.py` (the folder's `py/macro_rules.py` rewrites this file and explains the notation). -/

namespace H164391

open TM

/-- rule_right for D 0. -/
theorem r_right0 (L R : Tape) :
    steps (5) ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons false (L))))))), cons true (R), .E⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (cons true (R)))), .E⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons false (L))))))), cons true (R), .E⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (cons true (R)))), .E⟩ := rfl
  exact steps_congr trans hn (h0)

/-- rule_right: cfgR l (D (n+1) r) to cfgR (S (n+1) l) r. -/
theorem r_right (n : Nat) (L R : Tape) :
    steps (10 * n + 15) ⟨cons false (cons true (cons false (cons false (cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))))))), cons true (R), .E⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (rep (n) [true, false] (cons true (cons false (cons true (R))))))), .E⟩ := by
  have hn : 6 + (0 + ((n) * 10 + (9))) = 10 * n + 15 := by omega
  have h0 : steps 6 ⟨cons false (cons true (cons false (cons false (cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))))))), cons true (R), .E⟩ = some ⟨cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))), cons false (cons true (cons true (cons false (cons true (R))))), .E⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))), cons false (cons true (cons true (cons false (cons true (R))))), .E⟩ = some ⟨rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (L)))))), cons false (cons true (cons true (cons false (cons true (R))))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))) = rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (L)))))) from
      rep_rotate (n) [true] [true, true] [true, true] rfl (cons true (cons true (cons false (cons false (L)))))]
  have c2 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [false, true] R, .E⟩ = some ⟨L, app [false, true] (app [true, false] R), .E⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons false (cons true (R))), .E⟩ = some ⟨L, (cons false (cons true (rep n [true, false] R))), .E⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((n) * 10) ⟨rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (L)))))), cons false (cons true (cons true (cons false (cons true (R))))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons false (cons true (rep (n) [true, false] (cons true (cons false (cons true (R)))))), .E⟩ :=
    g2 (n) (cons true (cons true (cons true (cons false (cons false (L)))))) (cons true (cons false (cons true (R))))
  have h3 : steps 9 ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons false (cons true (rep (n) [true, false] (cons true (cons false (cons true (R)))))), .E⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (rep (n) [true, false] (cons true (cons false (cons true (R))))))), .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- rule_left: cfgL (S n l) r to cfgL l (D n r). -/
theorem r_left (n : Nat) (L R : Tape) :
    steps (2 * n + 7) ⟨cons true (cons true (L)), cons true (rep (n + 1) [false, true] (R)), .B⟩ = some ⟨rep (n + 1) [true, true] (cons true (cons false (cons false (L)))), R, .B⟩ := by
  have hn : 5 + ((n + 1) * 2) = 2 * n + 7 := by omega
  have h0 : steps 5 ⟨cons true (cons true (L)), cons true (rep (n + 1) [false, true] (R)), .B⟩ = some ⟨cons true (cons false (cons false (L))), rep (n + 1) [false, true] (R), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .B⟩ = some ⟨app [] (app [true, true] L), R, .B⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .B⟩ = some ⟨(rep n [true, true] L), R, .B⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((n + 1) * 2) ⟨cons true (cons false (cons false (L))), rep (n + 1) [false, true] (R), .B⟩ = some ⟨rep (n + 1) [true, true] (cons true (cons false (cons false (L)))), R, .B⟩ :=
    g1 (n + 1) (cons true (cons false (cons false (L)))) (R)
  exact steps_congr trans hn (steps_seq trans h0 (h1))

/-- rule_pairR: cfgR l (10 D(n+2) D(n+2) r) to cfgR (PL n l) (10 r). -/
theorem r_pair (n : Nat) (L R : Tape) :
    steps (24 * n + 116) ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (L)))))))))))))), cons true (R), .E⟩ = some ⟨cons false (cons true (cons false (cons false (cons true (cons false (L)))))), cons true (cons true (cons false (rep (n + 2) [true, false] (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .E⟩ := by
  have hn : 10 + (0 + ((n + 2) * 2 + (17 + (0 + ((n + 2) * 10 + (18 + (0 + ((n + 2) * 2 + (15 + (0 + ((n + 2) * 10 + (8)))))))))))) = 24 * n + 116 := by omega
  have h0 : steps 10 ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (L)))))))))))))), cons true (R), .E⟩ = some ⟨cons true (rep (n + 2) [true, true] (cons false (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (L)))))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))), .E⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (n + 2) [true, true] (cons false (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (L)))))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))), .E⟩ = some ⟨rep (n + 2) [true, true] (cons true (cons false (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (L)))))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (n + 2) [true, true] (cons false (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (L)))))))) = rep (n + 2) [true, true] (cons true (cons false (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (L)))))))) from
      rep_rotate (n + 2) [true] [true, true] [true, true] rfl (cons false (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (L)))))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true] R), .E⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true, true] R)), .E⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((n + 2) * 2) ⟨rep (n + 2) [true, true] (cons true (cons false (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (L)))))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))), .E⟩ = some ⟨cons true (cons false (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (L))))))), cons true (rep (n + 2) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))), .E⟩ :=
    g2 (n + 2) (cons true (cons false (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (L)))))))) (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))
  have h3 : steps 17 ⟨cons true (cons false (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (L))))))), cons true (rep (n + 2) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))), .E⟩ = some ⟨cons true (rep (n + 2) [true, true] (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ := rfl
  have h4 : steps 0 ⟨cons true (rep (n + 2) [true, true] (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ = some ⟨rep (n + 2) [true, true] (cons true (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ := by
    simp only [steps_zero, show cons true (rep (n + 2) [true, true] (cons false (cons false (L)))) = rep (n + 2) [true, true] (cons true (cons false (cons false (L)))) from
      rep_rotate (n + 2) [true] [true, true] [true, true] rfl (cons false (cons false (L)))]
  have c5 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [true, false, true] R, .A⟩ = some ⟨L, app [true, false, true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons true (cons false (cons true (R)))), .A⟩ = some ⟨L, (cons true (cons false (cons true (rep n [true, false] R)))), .A⟩ := fun n => cross_l trans c5 n
  have h5 : steps ((n + 2) * 10) ⟨rep (n + 2) [true, true] (cons true (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ = some ⟨cons true (cons false (cons false (L))), cons true (cons false (cons true (rep (n + 2) [true, false] (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))))), .A⟩ :=
    g5 (n + 2) (cons true (cons false (cons false (L)))) (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))
  have h6 : steps 18 ⟨cons true (cons false (cons false (L))), cons true (cons false (cons true (rep (n + 2) [true, false] (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))))), .A⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (L))))), cons false (rep (n + 2) [true, false] (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .B⟩ := rfl
  have h7 : steps 0 ⟨cons true (cons false (cons false (cons true (cons false (L))))), cons false (rep (n + 2) [true, false] (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .B⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (L))))), rep (n + 2) [false, true] (cons false (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .B⟩ := by
    simp only [steps_zero, show cons false (rep (n + 2) [true, false] (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))) = rep (n + 2) [false, true] (cons false (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))) from
      rep_rotate (n + 2) [false] [true, false] [false, true] rfl (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))]
  have c8 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .B⟩ = some ⟨app [] (app [true, true] L), R, .B⟩ := fun _ _ => rfl
  have g8 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .B⟩ = some ⟨(rep n [true, true] L), R, .B⟩ := fun n => cross_r trans c8 n
  have h8 : steps ((n + 2) * 2) ⟨cons true (cons false (cons false (cons true (cons false (L))))), rep (n + 2) [false, true] (cons false (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .B⟩ = some ⟨rep (n + 2) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))), cons false (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))), .B⟩ :=
    g8 (n + 2) (cons true (cons false (cons false (cons true (cons false (L)))))) (cons false (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))
  have h9 : steps 15 ⟨rep (n + 2) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))), cons false (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))), .B⟩ = some ⟨cons true (rep (n + 2) [true, true] (cons true (cons false (cons false (cons true (cons false (L))))))), cons true (cons false (cons true (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .A⟩ := rfl
  have h10 : steps 0 ⟨cons true (rep (n + 2) [true, true] (cons true (cons false (cons false (cons true (cons false (L))))))), cons true (cons false (cons true (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .A⟩ = some ⟨rep (n + 2) [true, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))), cons true (cons false (cons true (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .A⟩ := by
    simp only [steps_zero, show cons true (rep (n + 2) [true, true] (cons true (cons false (cons false (cons true (cons false (L))))))) = rep (n + 2) [true, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))) from
      rep_rotate (n + 2) [true] [true, true] [true, true] rfl (cons true (cons false (cons false (cons true (cons false (L))))))]
  have c11 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [true, false, true] R, .A⟩ = some ⟨L, app [true, false, true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have g11 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons true (cons false (cons true (R)))), .A⟩ = some ⟨L, (cons true (cons false (cons true (rep n [true, false] R)))), .A⟩ := fun n => cross_l trans c11 n
  have h11 : steps ((n + 2) * 10) ⟨rep (n + 2) [true, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))), cons true (cons false (cons true (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (L)))))), cons true (cons false (cons true (rep (n + 2) [true, false] (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ :=
    g11 (n + 2) (cons true (cons true (cons false (cons false (cons true (cons false (L))))))) (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))
  have h12 : steps 8 ⟨cons true (cons true (cons false (cons false (cons true (cons false (L)))))), cons true (cons false (cons true (rep (n + 2) [true, false] (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ = some ⟨cons false (cons true (cons false (cons false (cons true (cons false (L)))))), cons true (cons true (cons false (rep (n + 2) [true, false] (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (steps_seq trans h6 (steps_seq trans h7 (steps_seq trans h8 (steps_seq trans h9 (steps_seq trans h10 (steps_seq trans h11 (h12)))))))))))))

/-- rule_restart. -/
theorem r_restart (b : Nat) (L R : Tape) :
    steps (12 * b + 16) ⟨cons true (cons true (L)), rep (b + 1) [true, false] (cons true (cons true (cons true (R)))), .B⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (rep (b) [true, false] (R)))), .E⟩ := by
  have hn : 5 + (0 + ((b) * 2 + (3 + (0 + ((b) * 10 + (8)))))) = 12 * b + 16 := by omega
  have h0 : steps 5 ⟨cons true (cons true (L)), rep (b + 1) [true, false] (cons true (cons true (cons true (R)))), .B⟩ = some ⟨cons true (cons false (cons false (L))), cons false (rep (b) [true, false] (cons true (cons true (cons true (R))))), .B⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons false (cons false (L))), cons false (rep (b) [true, false] (cons true (cons true (cons true (R))))), .B⟩ = some ⟨cons true (cons false (cons false (L))), rep (b) [false, true] (cons false (cons true (cons true (cons true (R))))), .B⟩ := by
    simp only [steps_zero, show cons false (rep (b) [true, false] (cons true (cons true (cons true (R))))) = rep (b) [false, true] (cons false (cons true (cons true (cons true (R))))) from
      rep_rotate (b) [false] [true, false] [false, true] rfl (cons true (cons true (cons true (R))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .B⟩ = some ⟨app [] (app [true, true] L), R, .B⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .B⟩ = some ⟨(rep n [true, true] L), R, .B⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((b) * 2) ⟨cons true (cons false (cons false (L))), rep (b) [false, true] (cons false (cons true (cons true (cons true (R))))), .B⟩ = some ⟨rep (b) [true, true] (cons true (cons false (cons false (L)))), cons false (cons true (cons true (cons true (R)))), .B⟩ :=
    g2 (b) (cons true (cons false (cons false (L)))) (cons false (cons true (cons true (cons true (R)))))
  have h3 : steps 3 ⟨rep (b) [true, true] (cons true (cons false (cons false (L)))), cons false (cons true (cons true (cons true (R)))), .B⟩ = some ⟨cons true (rep (b) [true, true] (cons true (cons false (cons false (L))))), cons true (cons false (cons true (R))), .A⟩ := rfl
  have h4 : steps 0 ⟨cons true (rep (b) [true, true] (cons true (cons false (cons false (L))))), cons true (cons false (cons true (R))), .A⟩ = some ⟨rep (b) [true, true] (cons true (cons true (cons false (cons false (L))))), cons true (cons false (cons true (R))), .A⟩ := by
    simp only [steps_zero, show cons true (rep (b) [true, true] (cons true (cons false (cons false (L))))) = rep (b) [true, true] (cons true (cons true (cons false (cons false (L))))) from
      rep_rotate (b) [true] [true, true] [true, true] rfl (cons true (cons false (cons false (L))))]
  have c5 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [true, false, true] R, .A⟩ = some ⟨L, app [true, false, true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons true (cons false (cons true (R)))), .A⟩ = some ⟨L, (cons true (cons false (cons true (rep n [true, false] R)))), .A⟩ := fun n => cross_l trans c5 n
  have h5 : steps ((b) * 10) ⟨rep (b) [true, true] (cons true (cons true (cons false (cons false (L))))), cons true (cons false (cons true (R))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (L)))), cons true (cons false (cons true (rep (b) [true, false] (R)))), .A⟩ :=
    g5 (b) (cons true (cons true (cons false (cons false (L))))) (R)
  have h6 : steps 8 ⟨cons true (cons true (cons false (cons false (L)))), cons true (cons false (cons true (rep (b) [true, false] (R)))), .A⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (rep (b) [true, false] (R)))), .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- rule_turnJ. -/
theorem r_turnJ (b : Nat) (L R : Tape) :
    steps (12 * b + 10) ⟨cons true (cons true (cons false (cons false (L)))), rep (b) [true, false] (cons true (cons true (cons true (R)))), .C⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (rep (b) [true, false] (R)))), .E⟩ := by
  have hn : (b) * 2 + (2 + ((b) * 10 + (8))) = 12 * b + 10 := by omega
  have c0 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .C⟩ = some ⟨app [] (app [true, true] L), R, .C⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, false] R, .C⟩ = some ⟨(rep n [true, true] L), R, .C⟩ := fun n => cross_r trans c0 n
  have h0 : steps ((b) * 2) ⟨cons true (cons true (cons false (cons false (L)))), rep (b) [true, false] (cons true (cons true (cons true (R)))), .C⟩ = some ⟨rep (b) [true, true] (cons true (cons true (cons false (cons false (L))))), cons true (cons true (cons true (R))), .C⟩ :=
    g0 (b) (cons true (cons true (cons false (cons false (L))))) (cons true (cons true (cons true (R))))
  have h1 : steps 2 ⟨rep (b) [true, true] (cons true (cons true (cons false (cons false (L))))), cons true (cons true (cons true (R))), .C⟩ = some ⟨rep (b) [true, true] (cons true (cons true (cons false (cons false (L))))), cons true (cons false (cons true (R))), .A⟩ := rfl
  have c2 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [true, false, true] R, .A⟩ = some ⟨L, app [true, false, true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons true (cons false (cons true (R)))), .A⟩ = some ⟨L, (cons true (cons false (cons true (rep n [true, false] R)))), .A⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((b) * 10) ⟨rep (b) [true, true] (cons true (cons true (cons false (cons false (L))))), cons true (cons false (cons true (R))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (L)))), cons true (cons false (cons true (rep (b) [true, false] (R)))), .A⟩ :=
    g2 (b) (cons true (cons true (cons false (cons false (L))))) (R)
  have h3 : steps 8 ⟨cons true (cons true (cons false (cons false (L)))), cons true (cons false (cons true (rep (b) [true, false] (R)))), .A⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (rep (b) [true, false] (R)))), .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- rule_finishP. -/
theorem r_finishP (b : Nat) (L R : Tape) :
    steps (2 * b + 25) ⟨cons true (cons true (L)), rep (b + 1) [true, false] (cons false (cons true (cons true (cons false (cons true (R)))))), .B⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons true (rep (b) [true, true] (cons true (cons false (cons false (L)))))))))), R, .C⟩ := by
  have hn : 5 + (0 + ((b) * 2 + (20))) = 2 * b + 25 := by omega
  have h0 : steps 5 ⟨cons true (cons true (L)), rep (b + 1) [true, false] (cons false (cons true (cons true (cons false (cons true (R)))))), .B⟩ = some ⟨cons true (cons false (cons false (L))), cons false (rep (b) [true, false] (cons false (cons true (cons true (cons false (cons true (R))))))), .B⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons false (cons false (L))), cons false (rep (b) [true, false] (cons false (cons true (cons true (cons false (cons true (R))))))), .B⟩ = some ⟨cons true (cons false (cons false (L))), rep (b) [false, true] (cons false (cons false (cons true (cons true (cons false (cons true (R))))))), .B⟩ := by
    simp only [steps_zero, show cons false (rep (b) [true, false] (cons false (cons true (cons true (cons false (cons true (R))))))) = rep (b) [false, true] (cons false (cons false (cons true (cons true (cons false (cons true (R))))))) from
      rep_rotate (b) [false] [true, false] [false, true] rfl (cons false (cons true (cons true (cons false (cons true (R))))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .B⟩ = some ⟨app [] (app [true, true] L), R, .B⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .B⟩ = some ⟨(rep n [true, true] L), R, .B⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((b) * 2) ⟨cons true (cons false (cons false (L))), rep (b) [false, true] (cons false (cons false (cons true (cons true (cons false (cons true (R))))))), .B⟩ = some ⟨rep (b) [true, true] (cons true (cons false (cons false (L)))), cons false (cons false (cons true (cons true (cons false (cons true (R)))))), .B⟩ :=
    g2 (b) (cons true (cons false (cons false (L)))) (cons false (cons false (cons true (cons true (cons false (cons true (R)))))))
  have h3 : steps 20 ⟨rep (b) [true, true] (cons true (cons false (cons false (L)))), cons false (cons false (cons true (cons true (cons false (cons true (R)))))), .B⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons true (rep (b) [true, true] (cons true (cons false (cons false (L)))))))))), R, .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- rule_collide: cfgR l (10 D0 D0 r) to cfgJ l (D2 10 r). -/
theorem r_collide (L R : Tape) :
    steps (67) ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (L)))))))))))), cons true (R), .E⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons false (L))))))))))))), R, .C⟩ := by
  have hn : 40 + (27) = 67 := by omega
  have h0 : steps 40 ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (L)))))))))))), cons true (R), .E⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R))))))))), .B⟩ := rfl
  have h1 : steps 27 ⟨cons true (cons true (cons true (cons false (L)))), cons true (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R))))))))), .B⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (cons false (L))))))))))))), R, .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (h1))

/-- rule_leftJ: cfgJ (S n l) r to cfgL l (D (n+1) r). -/
theorem r_leftJ (n : Nat) (L R : Tape) :
    steps (2 * n + 3) ⟨cons true (cons true (cons false (cons false (L)))), cons true (rep (n + 1) [false, true] (R)), .C⟩ = some ⟨cons true (rep (n + 1) [true, true] (cons true (cons true (cons false (cons false (L)))))), R, .B⟩ := by
  have hn : 0 + ((n + 1) * 2 + (1)) = 2 * n + 3 := by omega
  have h0 : steps 0 ⟨cons true (cons true (cons false (cons false (L)))), cons true (rep (n + 1) [false, true] (R)), .C⟩ = some ⟨cons true (cons true (cons false (cons false (L)))), rep (n + 1) [true, false] (cons true (R)), .C⟩ := by
    simp only [steps_zero, show cons true (rep (n + 1) [false, true] (R)) = rep (n + 1) [true, false] (cons true (R)) from
      rep_rotate (n + 1) [true] [false, true] [true, false] rfl (R)]
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .C⟩ = some ⟨app [] (app [true, true] L), R, .C⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, false] R, .C⟩ = some ⟨(rep n [true, true] L), R, .C⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((n + 1) * 2) ⟨cons true (cons true (cons false (cons false (L)))), rep (n + 1) [true, false] (cons true (R)), .C⟩ = some ⟨rep (n + 1) [true, true] (cons true (cons true (cons false (cons false (L))))), cons true (R), .C⟩ :=
    g1 (n + 1) (cons true (cons true (cons false (cons false (L))))) (cons true (R))
  have h2 : steps 1 ⟨rep (n + 1) [true, true] (cons true (cons true (cons false (cons false (L))))), cons true (R), .C⟩ = some ⟨cons true (rep (n + 1) [true, true] (cons true (cons true (cons false (cons false (L)))))), R, .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The turn below for D 0. -/
theorem r_turnB0 (L R : Tape) :
    steps (9) ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons true (cons true (R)), .B⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (R))), .E⟩ := by
  have hn : 9 = 9 := by omega
  have h0 : steps 9 ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons true (cons true (R)), .B⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (R))), .E⟩ := rfl
  exact steps_congr trans hn (h0)

/-- A left sweep that meets 11 turns on the D word behind it: cfgL (11 l) (D (n+1) r) to cfgR ((10)^(n+2) l) r.  Not a PR 82 rule. -/
theorem r_turnB (n : Nat) (L R : Tape) :
    steps (10 * n + 19) ⟨cons true (cons true (cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))))), cons true (cons true (R)), .B⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (rep (n) [true, false] (cons true (cons false (R)))))), .E⟩ := by
  have hn : 10 + (0 + ((n) * 10 + (9))) = 10 * n + 19 := by omega
  have h0 : steps 10 ⟨cons true (cons true (cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))))), cons true (cons true (R)), .B⟩ = some ⟨cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))), cons false (cons true (cons true (cons false (R)))), .E⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))), cons false (cons true (cons true (cons false (R)))), .E⟩ = some ⟨rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (L)))))), cons false (cons true (cons true (cons false (R)))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))) = rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (L)))))) from
      rep_rotate (n) [true] [true, true] [true, true] rfl (cons true (cons true (cons false (cons false (L)))))]
  have c2 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [false, true] R, .E⟩ = some ⟨L, app [false, true] (app [true, false] R), .E⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons false (cons true (R))), .E⟩ = some ⟨L, (cons false (cons true (rep n [true, false] R))), .E⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((n) * 10) ⟨rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (L)))))), cons false (cons true (cons true (cons false (R)))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons false (cons true (rep (n) [true, false] (cons true (cons false (R))))), .E⟩ :=
    g2 (n) (cons true (cons true (cons true (cons false (cons false (L)))))) (cons true (cons false (R)))
  have h3 : steps 9 ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons false (cons true (rep (n) [true, false] (cons true (cons false (R))))), .E⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (rep (n) [true, false] (cons true (cons false (R)))))), .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- The even turn below for D 0. -/
theorem r_evenB0 (L R : Tape) :
    steps (24) ⟨cons true (cons true (cons true (cons true (cons false (cons false (L)))))), cons true (cons true (R)), .B⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (cons false (cons true (cons false (R)))), .B⟩ := by
  have hn : 24 = 24 := by omega
  have h0 : steps 24 ⟨cons true (cons true (cons true (cons true (cons false (cons false (L)))))), cons true (cons true (R)), .B⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (cons false (cons true (cons false (R)))), .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- The same turn on an even run of ones: cfgL (11 l) (1 D (n+1) r) to cfgL ((10)^(n+3) l) (10 r).  Not a PR 82 rule. -/
theorem r_evenB (n : Nat) (L R : Tape) :
    steps (10 * n + 34) ⟨cons true (cons true (cons true (cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (R)), .B⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (cons false (cons true (cons false (rep (n) [true, false] (cons true (cons false (R))))))), .B⟩ := by
  have hn : 11 + (0 + ((n) * 10 + (23))) = 10 * n + 34 := by omega
  have h0 : steps 11 ⟨cons true (cons true (cons true (cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L))))))))), cons true (cons true (R)), .B⟩ = some ⟨cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))), cons true (cons false (cons true (cons true (cons false (R))))), .A⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))), cons true (cons false (cons true (cons true (cons false (R))))), .A⟩ = some ⟨rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (L)))))), cons true (cons false (cons true (cons true (cons false (R))))), .A⟩ := by
    simp only [steps_zero, show cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))) = rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (L)))))) from
      rep_rotate (n) [true] [true, true] [true, true] rfl (cons true (cons true (cons false (cons false (L)))))]
  have c2 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [true, false, true] R, .A⟩ = some ⟨L, app [true, false, true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons true (cons false (cons true (R)))), .A⟩ = some ⟨L, (cons true (cons false (cons true (rep n [true, false] R)))), .A⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((n) * 10) ⟨rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (L)))))), cons true (cons false (cons true (cons true (cons false (R))))), .A⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons true (cons false (cons true (rep (n) [true, false] (cons true (cons false (R)))))), .A⟩ :=
    g2 (n) (cons true (cons true (cons true (cons false (cons false (L)))))) (cons true (cons false (R)))
  have h3 : steps 23 ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons true (cons false (cons true (rep (n) [true, false] (cons true (cons false (R)))))), .A⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (cons false (cons true (cons false (rep (n) [true, false] (cons true (cons false (R))))))), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- rule_defect0D: cfgR l (10 D0 D m r) to cfgJ l (D (m+2) 10 r). -/
theorem r_defect0 (m : Nat) (L R : Tape) :
    steps (12 * m + 67) ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L))))))))))))), cons true (R), .E⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))))))))))), R, .C⟩ := by
  have hn : 27 + (0 + ((m) * 10 + (18 + (0 + ((m) * 2 + (22)))))) = 12 * m + 67 := by omega
  have h0 : steps 27 ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L))))))))))))), cons true (R), .E⟩ = some ⟨cons true (rep (m) [true, true] (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R)))))))))), .A⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (m) [true, true] (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R)))))))))), .A⟩ = some ⟨rep (m) [true, true] (cons true (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R)))))))))), .A⟩ := by
    simp only [steps_zero, show cons true (rep (m) [true, true] (cons false (cons false (L)))) = rep (m) [true, true] (cons true (cons false (cons false (L)))) from
      rep_rotate (m) [true] [true, true] [true, true] rfl (cons false (cons false (L)))]
  have c2 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [true, false, true] R, .A⟩ = some ⟨L, app [true, false, true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons true (cons false (cons true (R)))), .A⟩ = some ⟨L, (cons true (cons false (cons true (rep n [true, false] R)))), .A⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((m) * 10) ⟨rep (m) [true, true] (cons true (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R)))))))))), .A⟩ = some ⟨cons true (cons false (cons false (L))), cons true (cons false (cons true (rep (m) [true, false] (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R))))))))))), .A⟩ :=
    g2 (m) (cons true (cons false (cons false (L)))) (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R))))))))
  have h3 : steps 18 ⟨cons true (cons false (cons false (L))), cons true (cons false (cons true (rep (m) [true, false] (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R))))))))))), .A⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (L))))), cons false (rep (m) [true, false] (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R))))))))), .B⟩ := rfl
  have h4 : steps 0 ⟨cons true (cons false (cons false (cons true (cons false (L))))), cons false (rep (m) [true, false] (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R))))))))), .B⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (L))))), rep (m) [false, true] (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R))))))))), .B⟩ := by
    simp only [steps_zero, show cons false (rep (m) [true, false] (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R))))))))) = rep (m) [false, true] (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R))))))))) from
      rep_rotate (m) [false] [true, false] [false, true] rfl (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R))))))))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .B⟩ = some ⟨app [] (app [true, true] L), R, .B⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .B⟩ = some ⟨(rep n [true, true] L), R, .B⟩ := fun n => cross_r trans c5 n
  have h5 : steps ((m) * 2) ⟨cons true (cons false (cons false (cons true (cons false (L))))), rep (m) [false, true] (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R))))))))), .B⟩ = some ⟨rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))), cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R)))))))), .B⟩ :=
    g5 (m) (cons true (cons false (cons false (cons true (cons false (L)))))) (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R)))))))))
  have h6 : steps 22 ⟨rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))), cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons true (R)))))))), .B⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))))))))))), R, .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- rule_defect1D: cfgR l (10 D1 D m r) to cfgL l (D0 D0 D (m+1) 10 r). -/
theorem r_defect1 (m : Nat) (L R : Tape) :
    steps (12 * m + 65) ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L))))))))))))))), cons true (R), .E⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))))))))))))), R, .B⟩ := by
  have hn : 29 + (0 + ((m) * 10 + (18 + (0 + ((m) * 2 + (18)))))) = 12 * m + 65 := by omega
  have h0 : steps 29 ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L))))))))))))))), cons true (R), .E⟩ = some ⟨cons true (rep (m) [true, true] (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .A⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (m) [true, true] (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .A⟩ = some ⟨rep (m) [true, true] (cons true (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .A⟩ := by
    simp only [steps_zero, show cons true (rep (m) [true, true] (cons false (cons false (L)))) = rep (m) [true, true] (cons true (cons false (cons false (L)))) from
      rep_rotate (m) [true] [true, true] [true, true] rfl (cons false (cons false (L)))]
  have c2 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [true, false, true] R, .A⟩ = some ⟨L, app [true, false, true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons true (cons false (cons true (R)))), .A⟩ = some ⟨L, (cons true (cons false (cons true (rep n [true, false] R)))), .A⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((m) * 10) ⟨rep (m) [true, true] (cons true (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .A⟩ = some ⟨cons true (cons false (cons false (L))), cons true (cons false (cons true (rep (m) [true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ :=
    g2 (m) (cons true (cons false (cons false (L)))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))
  have h3 : steps 18 ⟨cons true (cons false (cons false (L))), cons true (cons false (cons true (rep (m) [true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (L))))), cons false (rep (m) [true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))), .B⟩ := rfl
  have h4 : steps 0 ⟨cons true (cons false (cons false (cons true (cons false (L))))), cons false (rep (m) [true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))), .B⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (L))))), rep (m) [false, true] (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))), .B⟩ := by
    simp only [steps_zero, show cons false (rep (m) [true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))) = rep (m) [false, true] (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))) from
      rep_rotate (m) [false] [true, false] [false, true] rfl (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .B⟩ = some ⟨app [] (app [true, true] L), R, .B⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .B⟩ = some ⟨(rep n [true, true] L), R, .B⟩ := fun n => cross_r trans c5 n
  have h5 : steps ((m) * 2) ⟨cons true (cons false (cons false (cons true (cons false (L))))), rep (m) [false, true] (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))), .B⟩ = some ⟨rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))), cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))), .B⟩ :=
    g5 (m) (cons true (cons false (cons false (cons true (cons false (L)))))) (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))
  have h6 : steps 18 ⟨rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))), cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))))))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- rule_defect2D: cfgR l (10 D (n+2) D m r) to cfgR ((10)^(m+2) (11)^n S0 S0 l) (10 r). -/
theorem r_defect2 (m n : Nat) (L R : Tape) :
    steps (22 * m + 2 * n + 72) ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L)))))))))))))), cons true (R), .E⟩ = some ⟨cons false (cons true (cons false (cons false (cons true (cons false (L)))))), cons true (cons true (cons false (rep (m) [true, false] (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .E⟩ := by
  have hn : 10 + (0 + ((n + 2) * 2 + (17 + (0 + ((m) * 10 + (18 + (0 + ((m) * 2 + (15 + (0 + ((m) * 10 + (8)))))))))))) = 22 * m + 2 * n + 72 := by omega
  have h0 : steps 10 ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (n + 2) [true, true] (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L)))))))))))))), cons true (R), .E⟩ = some ⟨cons true (rep (n + 2) [true, true] (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L)))))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))), .E⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (n + 2) [true, true] (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L)))))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))), .E⟩ = some ⟨rep (n + 2) [true, true] (cons true (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L)))))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (n + 2) [true, true] (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L)))))))) = rep (n + 2) [true, true] (cons true (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L)))))))) from
      rep_rotate (n + 2) [true] [true, true] [true, true] rfl (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L)))))))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true] R), .E⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, true] L, (cons true (R)), .E⟩ = some ⟨L, (cons true (rep n [true, true] R)), .E⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((n + 2) * 2) ⟨rep (n + 2) [true, true] (cons true (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L)))))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))), .E⟩ = some ⟨cons true (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L))))))), cons true (rep (n + 2) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))), .E⟩ :=
    g2 (n + 2) (cons true (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L)))))))) (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))
  have h3 : steps 17 ⟨cons true (cons false (cons false (cons true (rep (m) [true, true] (cons false (cons false (L))))))), cons true (rep (n + 2) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))), .E⟩ = some ⟨cons true (rep (m) [true, true] (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ := rfl
  have h4 : steps 0 ⟨cons true (rep (m) [true, true] (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ = some ⟨rep (m) [true, true] (cons true (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ := by
    simp only [steps_zero, show cons true (rep (m) [true, true] (cons false (cons false (L)))) = rep (m) [true, true] (cons true (cons false (cons false (L)))) from
      rep_rotate (m) [true] [true, true] [true, true] rfl (cons false (cons false (L)))]
  have c5 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [true, false, true] R, .A⟩ = some ⟨L, app [true, false, true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons true (cons false (cons true (R)))), .A⟩ = some ⟨L, (cons true (cons false (cons true (rep n [true, false] R)))), .A⟩ := fun n => cross_l trans c5 n
  have h5 : steps ((m) * 10) ⟨rep (m) [true, true] (cons true (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ = some ⟨cons true (cons false (cons false (L))), cons true (cons false (cons true (rep (m) [true, false] (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))))), .A⟩ :=
    g5 (m) (cons true (cons false (cons false (L)))) (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))
  have h6 : steps 18 ⟨cons true (cons false (cons false (L))), cons true (cons false (cons true (rep (m) [true, false] (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))))), .A⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (L))))), cons false (rep (m) [true, false] (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .B⟩ := rfl
  have h7 : steps 0 ⟨cons true (cons false (cons false (cons true (cons false (L))))), cons false (rep (m) [true, false] (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .B⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (L))))), rep (m) [false, true] (cons false (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .B⟩ := by
    simp only [steps_zero, show cons false (rep (m) [true, false] (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))) = rep (m) [false, true] (cons false (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))) from
      rep_rotate (m) [false] [true, false] [false, true] rfl (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))]
  have c8 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .B⟩ = some ⟨app [] (app [true, true] L), R, .B⟩ := fun _ _ => rfl
  have g8 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .B⟩ = some ⟨(rep n [true, true] L), R, .B⟩ := fun n => cross_r trans c8 n
  have h8 : steps ((m) * 2) ⟨cons true (cons false (cons false (cons true (cons false (L))))), rep (m) [false, true] (cons false (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .B⟩ = some ⟨rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))), cons false (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))), .B⟩ :=
    g8 (m) (cons true (cons false (cons false (cons true (cons false (L)))))) (cons false (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))
  have h9 : steps 15 ⟨rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))), cons false (cons true (cons false (cons true (rep (n + 1) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))), .B⟩ = some ⟨cons true (rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L))))))), cons true (cons false (cons true (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .A⟩ := rfl
  have h10 : steps 0 ⟨cons true (rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L))))))), cons true (cons false (cons true (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .A⟩ = some ⟨rep (m) [true, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))), cons true (cons false (cons true (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .A⟩ := by
    simp only [steps_zero, show cons true (rep (m) [true, true] (cons true (cons false (cons false (cons true (cons false (L))))))) = rep (m) [true, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))) from
      rep_rotate (m) [true] [true, true] [true, true] rfl (cons true (cons false (cons false (cons true (cons false (L))))))]
  have c11 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [true, false, true] R, .A⟩ = some ⟨L, app [true, false, true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have g11 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons true (cons false (cons true (R)))), .A⟩ = some ⟨L, (cons true (cons false (cons true (rep n [true, false] R)))), .A⟩ := fun n => cross_l trans c11 n
  have h11 : steps ((m) * 10) ⟨rep (m) [true, true] (cons true (cons true (cons false (cons false (cons true (cons false (L))))))), cons true (cons false (cons true (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (L)))))), cons true (cons false (cons true (rep (m) [true, false] (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ :=
    g11 (m) (cons true (cons true (cons false (cons false (cons true (cons false (L))))))) (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))
  have h12 : steps 8 ⟨cons true (cons true (cons false (cons false (cons true (cons false (L)))))), cons true (cons false (cons true (rep (m) [true, false] (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .A⟩ = some ⟨cons false (cons true (cons false (cons false (cons true (cons false (L)))))), cons true (cons true (cons false (rep (m) [true, false] (cons true (cons false (rep (n) [true, true] (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))))), .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (steps_seq trans h6 (steps_seq trans h7 (steps_seq trans h8 (steps_seq trans h9 (steps_seq trans h10 (steps_seq trans h11 (h12)))))))))))))

/-- The rule below for D 0. -/
theorem r_paired0 (L R : Tape) :
    steps (11) ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L))))))))))), cons true (R), .E⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))), .E⟩ := by
  have hn : 11 = 11 := by omega
  have h0 : steps 11 ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (L))))))))))), cons true (R), .E⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))), .E⟩ := rfl
  exact steps_congr trans hn (h0)

/-- rule_paired for k = 1: cfgR l (1010 D (n+1) r) to cfgR ((10)^(n+1) 1101 S0 l) r. -/
theorem r_paired (n : Nat) (L R : Tape) :
    steps (10 * n + 21) ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))))))))))), cons true (R), .E⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (rep (n) [true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))), .E⟩ := by
  have hn : 12 + (0 + ((n) * 10 + (9))) = 10 * n + 21 := by omega
  have h0 : steps 12 ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))))))))))), cons true (R), .E⟩ = some ⟨cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))), cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))), .E⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))), cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))), .E⟩ = some ⟨rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (L)))))), cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (n) [true, true] (cons true (cons true (cons false (cons false (L)))))) = rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (L)))))) from
      rep_rotate (n) [true] [true, true] [true, true] rfl (cons true (cons true (cons false (cons false (L)))))]
  have c2 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [false, true] R, .E⟩ = some ⟨L, app [false, true] (app [true, false] R), .E⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons false (cons true (R))), .E⟩ = some ⟨L, (cons false (cons true (rep n [true, false] R))), .E⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((n) * 10) ⟨rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (L)))))), cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons false (cons true (rep (n) [true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))), .E⟩ :=
    g2 (n) (cons true (cons true (cons true (cons false (cons false (L)))))) (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))
  have h3 : steps 9 ⟨cons true (cons true (cons true (cons false (cons false (L))))), cons false (cons true (rep (n) [true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R)))))))))), .E⟩ = some ⟨cons false (cons true (cons false (cons false (L)))), cons true (cons true (cons false (rep (n) [true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons true (R))))))))))), .E⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- rule_even: cfgR l (1 D n r) to cfgL l (D (n+1) 10 r). -/
theorem r_even (n : Nat) (L R : Tape) :
    steps (12 * n + 29) ⟨cons false (cons true (cons false (cons false (cons true (cons true (rep (n) [true, true] (cons false (cons false (L))))))))), cons true (R), .E⟩ = some ⟨cons true (cons true (cons true (cons true (rep (n) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))))))), R, .B⟩ := by
  have hn : 7 + (0 + ((n) * 10 + (18 + (0 + ((n) * 2 + (4)))))) = 12 * n + 29 := by omega
  have h0 : steps 7 ⟨cons false (cons true (cons false (cons false (cons true (cons true (rep (n) [true, true] (cons false (cons false (L))))))))), cons true (R), .E⟩ = some ⟨cons true (rep (n) [true, true] (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (R)))))), .A⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (n) [true, true] (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (R)))))), .A⟩ = some ⟨rep (n) [true, true] (cons true (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (R)))))), .A⟩ := by
    simp only [steps_zero, show cons true (rep (n) [true, true] (cons false (cons false (L)))) = rep (n) [true, true] (cons true (cons false (cons false (L)))) from
      rep_rotate (n) [true] [true, true] [true, true] rfl (cons false (cons false (L)))]
  have c2 : ∀ L R : Tape, steps 10 ⟨app [true, true] L, app [true, false, true] R, .A⟩ = some ⟨L, app [true, false, true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 10) ⟨rep n [true, true] L, (cons true (cons false (cons true (R)))), .A⟩ = some ⟨L, (cons true (cons false (cons true (rep n [true, false] R)))), .A⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((n) * 10) ⟨rep (n) [true, true] (cons true (cons false (cons false (L)))), cons true (cons false (cons true (cons true (cons false (cons true (R)))))), .A⟩ = some ⟨cons true (cons false (cons false (L))), cons true (cons false (cons true (rep (n) [true, false] (cons true (cons false (cons true (R))))))), .A⟩ :=
    g2 (n) (cons true (cons false (cons false (L)))) (cons true (cons false (cons true (R))))
  have h3 : steps 18 ⟨cons true (cons false (cons false (L))), cons true (cons false (cons true (rep (n) [true, false] (cons true (cons false (cons true (R))))))), .A⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (L))))), cons false (rep (n) [true, false] (cons true (cons false (cons true (R))))), .B⟩ := rfl
  have h4 : steps 0 ⟨cons true (cons false (cons false (cons true (cons false (L))))), cons false (rep (n) [true, false] (cons true (cons false (cons true (R))))), .B⟩ = some ⟨cons true (cons false (cons false (cons true (cons false (L))))), rep (n) [false, true] (cons false (cons true (cons false (cons true (R))))), .B⟩ := by
    simp only [steps_zero, show cons false (rep (n) [true, false] (cons true (cons false (cons true (R))))) = rep (n) [false, true] (cons false (cons true (cons false (cons true (R))))) from
      rep_rotate (n) [false] [true, false] [false, true] rfl (cons true (cons false (cons true (R))))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .B⟩ = some ⟨app [] (app [true, true] L), R, .B⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [false, true] R, .B⟩ = some ⟨(rep n [true, true] L), R, .B⟩ := fun n => cross_r trans c5 n
  have h5 : steps ((n) * 2) ⟨cons true (cons false (cons false (cons true (cons false (L))))), rep (n) [false, true] (cons false (cons true (cons false (cons true (R))))), .B⟩ = some ⟨rep (n) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))), cons false (cons true (cons false (cons true (R)))), .B⟩ :=
    g5 (n) (cons true (cons false (cons false (cons true (cons false (L)))))) (cons false (cons true (cons false (cons true (R)))))
  have h6 : steps 4 ⟨rep (n) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))), cons false (cons true (cons false (cons true (R)))), .B⟩ = some ⟨cons true (cons true (cons true (cons true (rep (n) [true, true] (cons true (cons false (cons false (cons true (cons false (L)))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

/-- rule_collision: cfgL (001101 l) r to cfgJ l (1111 r). -/
theorem r_collB (L R : Tape) :
    steps (20) ⟨cons true (cons true (L)), cons false (cons false (cons true (cons true (cons false (cons true (R)))))), .B⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (L)))))))), R, .C⟩ := by
  have hn : 20 = 20 := by omega
  have h0 : steps 20 ⟨cons true (cons true (L)), cons false (cons false (cons true (cons true (cons false (cons true (R)))))), .B⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (L)))))))), R, .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- A call at the 1 that ends this machine's tape: cfgR l (1000 r) to cfgL l (D0 D0 1 r).  Not a PR 82 rule. -/
theorem r_end (L R : Tape) :
    steps (29) ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons false (L)))))))), cons true (R), .E⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L))))))))), R, .B⟩ := by
  have hn : 29 = 29 := by omega
  have h0 : steps 29 ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons false (L)))))))), cons true (R), .E⟩ = some ⟨cons true (cons true (cons true (cons false (cons false (cons true (cons false (cons false (cons true (L))))))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- E, reading 0, eats one reservoir block 100 on its left and leaves 110 on its right.  Not a PR 82 rule. -/
theorem r_Z (L R : Tape) :
    steps (5) ⟨cons true (cons false (cons false (L))), cons false (R), .E⟩ = some ⟨L, cons false (cons true (cons true (cons false (R)))), .E⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨cons true (cons false (cons false (L))), cons false (R), .E⟩ = some ⟨L, cons false (cons true (cons true (cons false (R)))), .E⟩ := rfl
  exact steps_congr trans hn (h0)

/-- cfgJ (110 l) r to cfgJ l (D0 r).  Not a PR 82 rule. -/
theorem r_ZJ (L R : Tape) :
    steps (7) ⟨cons true (cons true (cons false (cons false (L)))), cons true (cons true (cons false (R))), .C⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons false (L))))))), R, .C⟩ := by
  have hn : 7 = 7 := by omega
  have h0 : steps 7 ⟨cons true (cons true (cons false (cons false (L)))), cons true (cons true (cons false (R))), .C⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons false (L))))))), R, .C⟩ := rfl
  exact steps_congr trans hn (h0)

end H164391
