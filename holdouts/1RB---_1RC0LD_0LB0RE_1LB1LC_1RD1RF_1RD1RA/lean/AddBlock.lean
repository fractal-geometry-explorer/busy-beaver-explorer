import Merge

/-!
# The step that adds a block

`add_block`: from the left-end tape `0 a 0 a b^(8e+5) a^(z+5) R` the machine reaches the left-end tape
`0 a^10 0 a b a^(9e+5) 0 a b^(2e+2) a^(z+1) R`, for all e, z and every tape `R` (a = `10`, b = `110`): one block more, and
the count of the new block is even.  It is the inner pass of `Merge.lean` behind a head of fixed size.  Kernel only.
The two lemmas `addStart`, `addEnd` are generated with `tools/py/bbtools/symtm.py`.
-/

set_option maxRecDepth 100000

namespace H68492

open TM

/-- from `0 a 0 a b^(2c+3) a^(v+2) R` to the inner pass -/
theorem addStart (c v : Nat) (R : Tape) :
    steps (20 * c + 63) ⟨blank, cons false (cons false (cons true (cons false (cons false (cons true (cons false (rep (c + 1) [true, true, false, true, true, false] (cons true (cons true (cons false (rep (v + 2) [true, false] (R)))))))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))), cons false (cons true (cons false (rep (c + 1) [true, false, true, false, true, false] (cons false (cons true (cons false (cons true (rep (v + 1) [true, false] (R))))))))), .B⟩ := by
  have h0 : steps 27 ⟨blank, cons false (cons false (cons true (cons false (cons false (cons true (cons false (rep (c + 1) [true, true, false, true, true, false] (cons true (cons true (cons false (rep (v + 2) [true, false] (R)))))))))))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))), rep (c + 1) [true, true, false, true, true, false] (cons true (cons true (cons false (rep (v + 2) [true, false] (R))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 14 ⟨app [true] L, app [true, true, false, true, true, false] R, .D⟩ = some ⟨app [true] (app [true, false, true, false, true, false] L), R, .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 14) ⟨(cons true (L)), rep n [true, true, false, true, true, false] R, .D⟩ = some ⟨(cons true (rep n [true, false, true, false, true, false] L)), R, .D⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((c + 1) * 14) ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))), rep (c + 1) [true, true, false, true, true, false] (cons true (cons true (cons false (rep (v + 2) [true, false] (R))))), .D⟩ = some ⟨cons true (rep (c + 1) [true, false, true, false, true, false] (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))), cons true (cons true (cons false (rep (v + 2) [true, false] (R)))), .D⟩ :=
    g1 (c + 1) (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))) (cons true (cons true (cons false (rep (v + 2) [true, false] (R)))))
  have h2 : steps 14 ⟨cons true (rep (c + 1) [true, false, true, false, true, false] (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))), cons true (cons true (cons false (rep (v + 2) [true, false] (R)))), .D⟩ = some ⟨cons false (rep (c + 1) [true, false, true, false, true, false] (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))), cons true (cons false (cons true (cons false (cons true (rep (v + 1) [true, false] (R)))))), .B⟩ := rfl
  have h3 : steps 0 ⟨cons false (rep (c + 1) [true, false, true, false, true, false] (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))), cons true (cons false (cons true (cons false (cons true (rep (v + 1) [true, false] (R)))))), .B⟩ = some ⟨rep (c + 1) [false, true, false, true, false, true] (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))), cons true (cons false (cons true (cons false (cons true (rep (v + 1) [true, false] (R)))))), .B⟩ := by
    simp only [steps_zero, show cons false (rep (c + 1) [true, false, true, false, true, false] (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))) = rep (c + 1) [false, true, false, true, false, true] (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))) from
      rep_rotate (c + 1) [false] [true, false, true, false, true, false] [false, true, false, true, false, true] rfl (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))]
  have c4 : ∀ L R : Tape, steps 6 ⟨app [false, true, false, true, false, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [true, false, true, false, true, false] R), .B⟩ := fun _ _ => rfl
  have g4 : ∀ (n : Nat) (L R : Tape), steps (n * 6) ⟨rep n [false, true, false, true, false, true] L, (cons true (R)), .B⟩ = some ⟨L, (cons true (rep n [true, false, true, false, true, false] R)), .B⟩ := fun n => cross_l trans c4 n
  have h4 : steps ((c + 1) * 6) ⟨rep (c + 1) [false, true, false, true, false, true] (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))), cons true (cons false (cons true (cons false (cons true (rep (v + 1) [true, false] (R)))))), .B⟩ = some ⟨cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))), cons true (rep (c + 1) [true, false, true, false, true, false] (cons false (cons true (cons false (cons true (rep (v + 1) [true, false] (R))))))), .B⟩ :=
    g4 (c + 1) (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))) (cons false (cons true (cons false (cons true (rep (v + 1) [true, false] (R))))))
  have h5 : steps 2 ⟨cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))), cons true (rep (c + 1) [true, false, true, false, true, false] (cons false (cons true (cons false (cons true (rep (v + 1) [true, false] (R))))))), .B⟩ = some ⟨cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))), cons false (cons true (cons false (rep (c + 1) [true, false, true, false, true, false] (cons false (cons true (cons false (cons true (rep (v + 1) [true, false] (R))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 27 + ((c + 1) * 14 + (14 + (0 + ((c + 1) * 6 + (2)))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))


/-- inner pass over: to the ninth left-end event -/
theorem addEnd (b x : Nat) (R : Tape) :
    steps (6 * x + 364) ⟨cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))), cons true (rep (x + 9) [true, false] (cons false (cons true (cons false (rep (b) [true, true, false] (R)))))), .C⟩ = some ⟨blank, cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (x + 5) [true, false] (cons false (cons true (cons false (cons true (cons true (cons false (rep (b) [true, true, false] (R)))))))))))))))))))))))))))))))))), .B⟩ := by
  have h0 : steps 2 ⟨cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))), cons true (rep (x + 9) [true, false] (cons false (cons true (cons false (rep (b) [true, true, false] (R)))))), .C⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))), cons false (rep (x + 8) [true, false] (cons false (cons true (cons false (rep (b) [true, true, false] (R)))))), .F⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))), cons false (rep (x + 8) [true, false] (cons false (cons true (cons false (rep (b) [true, true, false] (R)))))), .F⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))), rep (x + 8) [false, true] (cons false (cons false (cons true (cons false (rep (b) [true, true, false] (R)))))), .F⟩ := by
    simp only [steps_zero, show cons false (rep (x + 8) [true, false] (cons false (cons true (cons false (rep (b) [true, true, false] (R)))))) = rep (x + 8) [false, true] (cons false (cons false (cons true (cons false (rep (b) [true, true, false] (R)))))) from
      rep_rotate (x + 8) [false] [true, false] [false, true] rfl (cons false (cons true (cons false (rep (b) [true, true, false] (R)))))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true] R, .F⟩ = some ⟨app [] (app [true, false] L), R, .F⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [false, true] R, .F⟩ = some ⟨(rep n [true, false] L), R, .F⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((x + 8) * 4) ⟨cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))), rep (x + 8) [false, true] (cons false (cons false (cons true (cons false (rep (b) [true, true, false] (R)))))), .F⟩ = some ⟨rep (x + 8) [true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))), cons false (cons false (cons true (cons false (rep (b) [true, true, false] (R))))), .F⟩ :=
    g2 (x + 8) (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))) (cons false (cons false (cons true (cons false (rep (b) [true, true, false] (R))))))
  have h3 : steps 5 ⟨rep (x + 8) [true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))), cons false (cons false (cons true (cons false (rep (b) [true, true, false] (R))))), .F⟩ = some ⟨cons false (rep (x + 6) [true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))), cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (b) [true, true, false] (R)))))))), .B⟩ := rfl
  have h4 : steps 0 ⟨cons false (rep (x + 6) [true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))), cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (b) [true, true, false] (R)))))))), .B⟩ = some ⟨rep (x + 6) [false, true] (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))), cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (b) [true, true, false] (R)))))))), .B⟩ := by
    simp only [steps_zero, show cons false (rep (x + 6) [true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))) = rep (x + 6) [false, true] (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))) from
      rep_rotate (x + 6) [false] [true, false] [false, true] rfl (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [true, false] R), .B⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [false, true] L, (cons true (R)), .B⟩ = some ⟨L, (cons true (rep n [true, false] R)), .B⟩ := fun n => cross_l trans c5 n
  have h5 : steps ((x + 6) * 2) ⟨rep (x + 6) [false, true] (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))), cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (b) [true, true, false] (R)))))))), .B⟩ = some ⟨cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))), cons true (rep (x + 6) [true, false] (cons false (cons true (cons false (cons true (cons true (cons false (rep (b) [true, true, false] (R))))))))), .B⟩ :=
    g5 (x + 6) (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))) (cons false (cons true (cons false (cons true (cons true (cons false (rep (b) [true, true, false] (R))))))))
  have h6 : steps 313 ⟨cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))), cons true (rep (x + 6) [true, false] (cons false (cons true (cons false (cons true (cons true (cons false (rep (b) [true, true, false] (R))))))))), .B⟩ = some ⟨blank, cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (x + 5) [true, false] (cons false (cons true (cons false (cons true (cons true (cons false (rep (b) [true, true, false] (R)))))))))))))))))))))))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 2 + (0 + ((x + 8) * 4 + (5 + (0 + ((x + 6) * 2 + (313))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))


/-- What waits on the left while the inner pass runs behind the short head. -/
def SHORT : Tape := cons false (cons true (cons false (cons false (cons true blank))))

/-- **The step that adds a block.** -/
theorem add_block (R : Tape) (e z : Nat) : ∃ t,
    steps t (LE0 (rep (z + 5) [true, false] R) 1 (8 * e + 5)) =
      some (LE0 (rep (9 * e + 5) [true, false] (NXT (2 * e + 2) (rep (z + 1) [true, false] R))) 10 1) := by
  have h1 : ∃ t, steps t (LE0 (rep (z + 5) [true, false] R) 1 (8 * e + 5)) =
      some (EAT SHORT (rep (z + 3) [true, false] R) 4 (12 * e + 7) 1) := by
    refine cast_run ⟨_, addStart (4 * e + 1) (z + 3) R⟩ (Eq.symm ?_) ?_
    · unfold LE0
      rw [show 8 * e + 5 = 2 * (4 * e + 1 + 1) + 1 by omega, rep_add (2 * (4 * e + 1 + 1)) 1, ← rep_two]
      rfl
    · unfold EAT SHORT
      rw [rep_a3 (4 * e + 1 + 1), show 12 * e + 7 = 1 + 3 * (4 * e + 1 + 1) by omega, rep_add 1]
      rfl
  refine seqE h1 ?_
  refine seqE (cast_run (eats SHORT (rep (z + 3) [true, false] R) (6 * e + 3) 4 0 1) (by congr 1; omega) rfl) ?_
  refine seqE (cast_run (convE_round SHORT R (6 * e) (3 * e) z) (by congr 1 <;> omega) rfl) ?_
  refine seqE (cast_run (unwinds SHORT (rep (z + 1) [true, false] R) (9 * e + 7) (2 * e) 2 1) (by congr 1 <;> omega) rfl) ?_
  refine cast_run ⟨_, addEnd (1 + 2 * e) (9 * e + 1) (rep (z + 1) [true, false] R)⟩ rfl ?_
  unfold LE0 NXT
  rw [show 9 * e + 1 + 5 = 1 + (9 * e + 5) by omega, rep_add 1 (9 * e + 5), show 2 * e + 2 = 1 + (1 + 2 * e) by omega, rep_add 1 (1 + 2 * e)]
  rfl

#print axioms add_block

end H68492
