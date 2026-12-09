import MirrorMachine

/-! The sweep and the merge of the tick in the form of `TM/ClockPhase.lean` (block `1^(6+4j)`, as for `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`), written by `bbtools.symtm.prove` (`holdouts/R02-clock-word/py/gen_stdrules.py`). -/

namespace H44966M

open TM

/-- The sweep: `0 0 0 0 F> 1^(6+4n) 0` becomes `0 0 0 1 0^(6+4n) A> 0`. -/
theorem std_sweep (n : Nat) (L R : Tape) :
    steps (4 * n + 10) ⟨cons false (cons false (cons false (cons false (L)))), cons true (cons true (cons true (cons true (cons true (cons true (rep (4 * n) [true] (cons false (R)))))))), .F⟩ = some ⟨rep (4 * n) [false] (cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons false (cons false (cons false (L))))))))))), cons false (R), .A⟩ := by
  have h0 : steps 10 ⟨cons false (cons false (cons false (cons false (L)))), cons true (cons true (cons true (cons true (cons true (cons true (rep (4 * n) [true] (cons false (R)))))))), .F⟩ = some ⟨cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons false (cons false (cons false (L)))))))))), rep (4 * n) [true] (cons false (R)), .A⟩ := rfl
  have c1 : ∀ L R : Tape, steps 1 ⟨app [] L, app [true] R, .A⟩ = some ⟨app [] (app [false] L), R, .A⟩ := fun _ _ => rfl
  have h1 : steps ((4 * n) * 1) ⟨cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons false (cons false (cons false (L)))))))))), rep (4 * n) [true] (cons false (R)), .A⟩ = some ⟨rep (4 * n) [false] (cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons false (cons false (cons false (L))))))))))), cons false (R), .A⟩ :=
    cross_r trans c1 (4 * n) (cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons false (cons false (cons false (L))))))))))) (cons false (R))
  exact steps_congr trans (a := 10 + ((4 * n) * 1)) (by omega) (steps_seq trans h0 (h1))

/-- The merge: `0 0 0 1 F> 1` becomes `F> 1 1 1 1 1`. -/
theorem std_merge (L R : Tape) :
    steps (14) ⟨cons true (cons false (cons false (cons false (L)))), cons true (R), .F⟩ = some ⟨L, cons true (cons true (cons true (cons true (cons true (R))))), .F⟩ := by
  have h0 : steps 14 ⟨cons true (cons false (cons false (cons false (L)))), cons true (R), .F⟩ = some ⟨L, cons true (cons true (cons true (cons true (cons true (R))))), .F⟩ := rfl
  exact steps_congr trans (a := 14) (by omega) (h0)

end H44966M
