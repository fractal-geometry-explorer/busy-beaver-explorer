import Machine

/-! # 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA: proved rules

The two block rewrites of a level: A going left turns each block `1^(6j+1) 00` into `110 (10)^(3j)`, C going right turns it back. Proved for every count and every tape around them by `tools/py/bbtools/symtm.py` (the folder's `py/rules.py` rewrites this file). -/

namespace H164391

open TM

/-- A going left over one block 1^(6j+1) 00 of level j rewrites it as 110 (10)^(3j); the word 10 next to the head travels along. -/
theorem block_A (j : Nat) (L R : Tape) :
    steps (30 * j + 5) ⟨cons false (cons false (rep (j) [true, true, true, true, true, true] (cons true (L)))), cons true (cons false (R)), .A⟩ = some ⟨L, cons true (cons false (cons true (rep (j) [true, false, true, false, true, false] (cons true (cons false (R)))))), .A⟩ := by
  have hn : 4 + ((j) * 30 + (1)) = 30 * j + 5 := by omega
  have h0 : steps 4 ⟨cons false (cons false (rep (j) [true, true, true, true, true, true] (cons true (L)))), cons true (cons false (R)), .A⟩ = some ⟨rep (j) [true, true, true, true, true, true] (cons true (L)), cons false (cons true (cons true (cons false (R)))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 30 ⟨app [true, true, true, true, true, true] L, app [false, true] R, .E⟩ = some ⟨L, app [false, true] (app [true, false, true, false, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((j) * 30) ⟨rep (j) [true, true, true, true, true, true] (cons true (L)), cons false (cons true (cons true (cons false (R)))), .E⟩ = some ⟨cons true (L), cons false (cons true (rep (j) [true, false, true, false, true, false] (cons true (cons false (R))))), .E⟩ :=
    cross_l trans c1 (j) (cons true (L)) (cons true (cons false (R)))
  have h2 : steps 1 ⟨cons true (L), cons false (cons true (rep (j) [true, false, true, false, true, false] (cons true (cons false (R))))), .E⟩ = some ⟨L, cons true (cons false (cons true (rep (j) [true, false, true, false, true, false] (cons true (cons false (R)))))), .A⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- C going right over one unit 110 (10)^(3j) rewrites it back as 00 1^(6j+1) (the same block, one cell further on); the 1 left of the head travels along. -/
theorem block_C (j : Nat) (L R : Tape) :
    steps (6 * j + 7) ⟨cons true (L), cons true (cons true (cons false (rep (j) [true, false, true, false, true, false] (R)))), .C⟩ = some ⟨cons true (rep (j) [true, true, true, true, true, true] (cons true (cons false (cons false (L))))), R, .C⟩ := by
  have hn : 6 + (0 + ((j) * 6 + (1))) = 6 * j + 7 := by omega
  have h0 : steps 6 ⟨cons true (L), cons true (cons true (cons false (rep (j) [true, false, true, false, true, false] (R)))), .C⟩ = some ⟨cons true (cons false (cons false (L))), cons false (rep (j) [true, false, true, false, true, false] (R)), .B⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons false (cons false (L))), cons false (rep (j) [true, false, true, false, true, false] (R)), .B⟩ = some ⟨cons true (cons false (cons false (L))), rep (j) [false, true, false, true, false, true] (cons false (R)), .B⟩ := by
    simp only [steps_zero, show cons false (rep (j) [true, false, true, false, true, false] (R)) = rep (j) [false, true, false, true, false, true] (cons false (R)) from
      rep_rotate (j) [false] [true, false, true, false, true, false] [false, true, false, true, false, true] rfl (R)]
  have c2 : ∀ L R : Tape, steps 6 ⟨app [] L, app [false, true, false, true, false, true] R, .B⟩ = some ⟨app [] (app [true, true, true, true, true, true] L), R, .B⟩ := fun _ _ => rfl
  have h2 : steps ((j) * 6) ⟨cons true (cons false (cons false (L))), rep (j) [false, true, false, true, false, true] (cons false (R)), .B⟩ = some ⟨rep (j) [true, true, true, true, true, true] (cons true (cons false (cons false (L)))), cons false (R), .B⟩ :=
    cross_r trans c2 (j) (cons true (cons false (cons false (L)))) (cons false (R))
  have h3 : steps 1 ⟨rep (j) [true, true, true, true, true, true] (cons true (cons false (cons false (L)))), cons false (R), .B⟩ = some ⟨cons true (rep (j) [true, true, true, true, true, true] (cons true (cons false (cons false (L))))), R, .C⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

end H164391
