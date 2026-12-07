import Machine

/-! # 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: the cell rules of one round trip

Written by `py/gen_rules.py` (`bbtools.symtm.prove`); every theorem is a chain of `rfl` steps and shift rules. -/

namespace H140963

open TM

/-- the left end: D on the first cell of `0 1 1 0 1 1` turns right, B ends on the last 1 -/
theorem start (R : Tape) :
    steps (15) ⟨blank, cons false (cons true (cons true (cons false (cons true (cons true (R)))))), .D⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (blank)))))), cons true (R), .B⟩ := by
  have h0 : steps 15 ⟨blank, cons false (cons true (cons true (cons false (cons true (cons true (R)))))), .D⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (blank)))))), cons true (R), .B⟩ := rfl
  exact steps_congr trans (a := 15) (by omega) (h0)

/-- B crosses one digit `0 0 1 1 (0 1 1)^(b+1)` to the right and stops on its last cell -/
theorem digitR (b : Nat) (L R : Tape) :
    steps (5 * b + 15) ⟨L, cons true (cons false (cons false (cons true (cons true (rep (b + 1) [false, true, true] (R)))))), .B⟩ = some ⟨rep (b) [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))), cons true (R), .B⟩ := by
  have h0 : steps 15 ⟨L, cons true (cons false (cons false (cons true (cons true (rep (b + 1) [false, true, true] (R)))))), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))), cons true (rep (b) [false, true, true] (R)), .B⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))), cons true (rep (b) [false, true, true] (R)), .B⟩ = some ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))), rep (b) [true, false, true] (cons true (R)), .B⟩ := by
    simp only [steps_zero, show cons true (rep (b) [false, true, true] (R)) = rep (b) [true, false, true] (cons true (R)) from
      rep_rotate (b) [true] [false, true, true] [true, false, true] rfl (R)]
  have c2 : ∀ L R : Tape, steps 5 ⟨app [] L, app [true, false, true] R, .B⟩ = some ⟨app [] (app [true, false, true] L), R, .B⟩ := fun _ _ => rfl
  have h2 : steps ((b) * 5) ⟨cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))), rep (b) [true, false, true] (cons true (R)), .B⟩ = some ⟨rep (b) [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))), cons true (R), .B⟩ :=
    cross_r trans c2 (b) (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))) (cons true (R))
  exact steps_congr trans (a := 15 + (0 + ((b) * 5))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- the right end: B turns into D, which crosses the last digit back -/
theorem turn (c : Nat) (L : Tape) :
    steps (7 * c + 5) ⟨rep (c) [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))), cons true (blank), .B⟩ = some ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))), cons false (rep (c) [true, true, false] (cons true (cons true (blank)))), .D⟩ := by
  have h0 : steps 5 ⟨rep (c) [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))), cons true (blank), .B⟩ = some ⟨cons true (rep (c) [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))), cons false (cons true (cons true (blank))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (c) [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))), cons false (cons true (cons true (blank))), .D⟩ = some ⟨rep (c) [true, true, false] (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))), cons false (cons true (cons true (blank))), .D⟩ := by
    simp only [steps_zero, show cons true (rep (c) [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))) = rep (c) [true, true, false] (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))) from
      rep_rotate (c) [true] [true, false, true] [true, true, false] rfl (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))]
  have c2 : ∀ L R : Tape, steps 7 ⟨app [true, true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [true, true, false] R), .D⟩ := fun _ _ => rfl
  have h2 : steps ((c) * 7) ⟨rep (c) [true, true, false] (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))), cons false (cons true (cons true (blank))), .D⟩ = some ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))), cons false (rep (c) [true, true, false] (cons true (cons true (blank)))), .D⟩ :=
    cross_l trans c2 (c) (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))) (cons true (cons true (blank)))
  exact steps_congr trans (a := 5 + (0 + ((c) * 7))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- D crosses one digit to the left, leaving it as `0 (1 1 0)^b 1 1 0 1 1 0` -/
theorem digitL (b : Nat) (L R : Tape) :
    steps (7 * b + 9) ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (rep (b) [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))))))))))), cons false (R), .D⟩ = some ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))), cons false (rep (b) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .D⟩ := by
  have h0 : steps 9 ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (rep (b) [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))))))))))), cons false (R), .D⟩ = some ⟨cons true (rep (b) [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))), cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (b) [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))), cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .D⟩ = some ⟨rep (b) [true, true, false] (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))), cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .D⟩ := by
    simp only [steps_zero, show cons true (rep (b) [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))) = rep (b) [true, true, false] (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))) from
      rep_rotate (b) [true] [true, false, true] [true, true, false] rfl (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))]
  have c2 : ∀ L R : Tape, steps 7 ⟨app [true, true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [true, true, false] R), .D⟩ := fun _ _ => rfl
  have h2 : steps ((b) * 7) ⟨rep (b) [true, true, false] (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))), cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .D⟩ = some ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L)))))))), cons false (rep (b) [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .D⟩ :=
    cross_l trans c2 (b) (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (L))))))))) (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))
  exact steps_congr trans (a := 9 + (0 + ((b) * 7))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- the left end: D writes the new digit 2 and is back at the left end -/
theorem finish (R : Tape) :
    steps (18) ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (blank)))))))))))))), cons false (R), .D⟩ = some ⟨blank, cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))))), .D⟩ := by
  have h0 : steps 18 ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (blank)))))))))))))), cons false (R), .D⟩ = some ⟨blank, cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))))), .D⟩ := rfl
  exact steps_congr trans (a := 18) (by omega) (h0)

end H140963
