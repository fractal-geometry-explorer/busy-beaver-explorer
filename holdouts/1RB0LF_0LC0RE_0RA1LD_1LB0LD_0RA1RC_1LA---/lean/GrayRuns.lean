import Machine

/-! One carry at the first block of the tail, for every size of the block and every tape around it; written by `py/gen_grayruns.py` (bbtools.symtm.prove). -/

namespace H129771

open TM

/-- The carry turns behind an odd block that ends in 0. -/
theorem odd_run (d : Nat) (L R : Tape) :
    steps (12 * d + 12) ⟨cons false (cons false (cons true (cons true (L)))), rep (d) [true, false, true, false] (cons true (cons false (cons false (R)))), .A⟩ = some ⟨L, cons true (cons false (cons true (cons false (cons true (rep (d) [false, true, false, true] (cons true (cons false (R)))))))), .D⟩ := by
  have hn : (d) * 8 + (8 + (0 + ((d) * 4 + (4)))) = 12 * d + 12 := by omega
  have c0 : ∀ L R : Tape, steps 8 ⟨app [false, false] L, app [true, false, true, false] R, .A⟩ = some ⟨app [false, false] (app [true, false, false, true] L), R, .A⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 8) ⟨(cons false (cons false (L))), rep n [true, false, true, false] R, .A⟩ = some ⟨(cons false (cons false (rep n [true, false, false, true] L))), R, .A⟩ := fun n => cross_r trans c0 n
  have h0 : steps ((d) * 8) ⟨cons false (cons false (cons true (cons true (L)))), rep (d) [true, false, true, false] (cons true (cons false (cons false (R)))), .A⟩ = some ⟨cons false (cons false (rep (d) [true, false, false, true] (cons true (cons true (L))))), cons true (cons false (cons false (R))), .A⟩ :=
    g0 (d) (cons true (cons true (L))) (cons true (cons false (cons false (R))))
  have h1 : steps 8 ⟨cons false (cons false (rep (d) [true, false, false, true] (cons true (cons true (L))))), cons true (cons false (cons false (R))), .A⟩ = some ⟨cons false (cons true (rep (d) [true, false, false, true] (cons true (cons true (L))))), cons false (cons true (cons false (R))), .D⟩ := rfl
  have h2 : steps 0 ⟨cons false (cons true (rep (d) [true, false, false, true] (cons true (cons true (L))))), cons false (cons true (cons false (R))), .D⟩ = some ⟨rep (d) [false, true, true, false] (cons false (cons true (cons true (cons true (L))))), cons false (cons true (cons false (R))), .D⟩ := by
    simp only [steps_zero, show cons false (cons true (rep (d) [true, false, false, true] (cons true (cons true (L))))) = rep (d) [false, true, true, false] (cons false (cons true (cons true (cons true (L))))) from
      rep_rotate (d) [false, true] [true, false, false, true] [false, true, true, false] rfl (cons true (cons true (L)))]
  have c3 : ∀ L R : Tape, steps 4 ⟨app [false, true, true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true, false, true] R), .D⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [false, true, true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true, false, true] R)), .D⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((d) * 4) ⟨rep (d) [false, true, true, false] (cons false (cons true (cons true (cons true (L))))), cons false (cons true (cons false (R))), .D⟩ = some ⟨cons false (cons true (cons true (cons true (L)))), cons false (rep (d) [false, true, false, true] (cons true (cons false (R)))), .D⟩ :=
    g3 (d) (cons false (cons true (cons true (cons true (L))))) (cons true (cons false (R)))
  have h4 : steps 4 ⟨cons false (cons true (cons true (cons true (L)))), cons false (rep (d) [false, true, false, true] (cons true (cons false (R)))), .D⟩ = some ⟨L, cons true (cons false (cons true (cons false (cons true (rep (d) [false, true, false, true] (cons true (cons false (R)))))))), .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- The carry crosses an even block that ends in 1 and stands before the next block as it stood before this one. -/
theorem even_in (d : Nat) (L R : Tape) :
    steps (8 * d + 13) ⟨cons false (cons false (cons true (cons true (L)))), rep (d + 1) [true, false, true, false] (cons true (R)), .A⟩ = some ⟨cons false (cons false (cons true (rep (d + 1) [true, false, false, true] (cons true (cons true (L)))))), R, .A⟩ := by
  have hn : (d + 1) * 8 + (5) = 8 * d + 13 := by omega
  have c0 : ∀ L R : Tape, steps 8 ⟨app [false, false] L, app [true, false, true, false] R, .A⟩ = some ⟨app [false, false] (app [true, false, false, true] L), R, .A⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 8) ⟨(cons false (cons false (L))), rep n [true, false, true, false] R, .A⟩ = some ⟨(cons false (cons false (rep n [true, false, false, true] L))), R, .A⟩ := fun n => cross_r trans c0 n
  have h0 : steps ((d + 1) * 8) ⟨cons false (cons false (cons true (cons true (L)))), rep (d + 1) [true, false, true, false] (cons true (R)), .A⟩ = some ⟨cons false (cons false (rep (d + 1) [true, false, false, true] (cons true (cons true (L))))), cons true (R), .A⟩ :=
    g0 (d + 1) (cons true (cons true (L))) (cons true (R))
  have h1 : steps 5 ⟨cons false (cons false (rep (d + 1) [true, false, false, true] (cons true (cons true (L))))), cons true (R), .A⟩ = some ⟨cons false (cons false (cons true (rep (d + 1) [true, false, false, true] (cons true (cons true (L)))))), R, .A⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (h1))

/-- The way back over that block. -/
theorem even_out (d : Nat) (L S : Tape) :
    steps (4 * d + 4) ⟨cons false (cons true (rep (d) [true, false, false, true] (cons true (cons true (L))))), cons false (cons false (cons false (cons true (cons false (S))))), .D⟩ = some ⟨L, cons true (cons false (cons true (cons false (cons true (rep (d) [false, true, false, true] (cons false (cons false (cons true (cons false (S)))))))))), .D⟩ := by
  have hn : 0 + ((d) * 4 + (4)) = 4 * d + 4 := by omega
  have h0 : steps 0 ⟨cons false (cons true (rep (d) [true, false, false, true] (cons true (cons true (L))))), cons false (cons false (cons false (cons true (cons false (S))))), .D⟩ = some ⟨rep (d) [false, true, true, false] (cons false (cons true (cons true (cons true (L))))), cons false (cons false (cons false (cons true (cons false (S))))), .D⟩ := by
    simp only [steps_zero, show cons false (cons true (rep (d) [true, false, false, true] (cons true (cons true (L))))) = rep (d) [false, true, true, false] (cons false (cons true (cons true (cons true (L))))) from
      rep_rotate (d) [false, true] [true, false, false, true] [false, true, true, false] rfl (cons true (cons true (L)))]
  have c1 : ∀ L R : Tape, steps 4 ⟨app [false, true, true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true, false, true] R), .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [false, true, true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true, false, true] R)), .D⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((d) * 4) ⟨rep (d) [false, true, true, false] (cons false (cons true (cons true (cons true (L))))), cons false (cons false (cons false (cons true (cons false (S))))), .D⟩ = some ⟨cons false (cons true (cons true (cons true (L)))), cons false (rep (d) [false, true, false, true] (cons false (cons false (cons true (cons false (S)))))), .D⟩ :=
    g1 (d) (cons false (cons true (cons true (cons true (L))))) (cons false (cons false (cons true (cons false (S)))))
  have h2 : steps 4 ⟨cons false (cons true (cons true (cons true (L)))), cons false (rep (d) [false, true, false, true] (cons false (cons false (cons true (cons false (S)))))), .D⟩ = some ⟨L, cons true (cons false (cons true (cons false (cons true (rep (d) [false, true, false, true] (cons false (cons false (cons true (cons false (S)))))))))), .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

end H129771
