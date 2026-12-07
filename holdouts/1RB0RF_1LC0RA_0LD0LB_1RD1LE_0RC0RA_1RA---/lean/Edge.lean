import Death

/-!
# A wall born at the tape's right edge

Hand-checked statement around a generated lemma (`redge_gen`, from `bbtools.symtm.prove`). In the blank-tape run
of 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---, every wall whose first anchor is `(n, 297, 1)` (13 of them before
step 2·10^9) is born 1,250 steps after a right turn at the edge with the right end
`... 0 0 (01)^(c+5) 0 0 1 0 1 1 0 1 0 1 0 [C] 1 1` followed by blank tape. The head runs left over the last block,
turns at the `0 0` before it and writes `1 1 0 0` there; the next start of pass R2 behind it is the new wall's
first anchor, with first block `c + 4` and second block 1.
-/

namespace H118323
open TM

theorem redge_gen (a c : Nat) (L : Tape) :
    steps (4 * c + 77) ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (rep (c + 5) [true, false] (cons false (cons false (rep (a + 5) [true, false] (L))))))))))))))), cons true (cons true (blank)), .C⟩ = some ⟨cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (rep (c + 4) [false, true] (cons false (cons false (cons true (rep (a + 5) [true, false] (L)))))))))))))), cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))), .A⟩ := by
  have h0 : steps 16 ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (rep (c + 5) [true, false] (cons false (cons false (rep (a + 5) [true, false] (L))))))))))))))), cons true (cons true (blank)), .C⟩ = some ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (rep (c + 5) [true, false] (cons false (cons false (rep (a + 5) [true, false] (L))))))))))))))))), blank, .A⟩ := rfl
  have h1 : steps 16 ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (rep (c + 5) [true, false] (cons false (cons false (rep (a + 5) [true, false] (L))))))))))))))))), blank, .A⟩ = some ⟨cons false (rep (c + 5) [true, false] (cons false (cons false (rep (a + 5) [true, false] (L))))), cons false (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank)))))))))))))), .B⟩ := rfl
  have h2 : steps 5 ⟨cons false (rep (c + 5) [true, false] (cons false (cons false (rep (a + 5) [true, false] (L))))), cons false (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank)))))))))))))), .B⟩ = some ⟨rep (c + 4) [true, false] (cons false (cons false (rep (a + 5) [true, false] (L)))), cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))))))))))))), .B⟩ := rfl
  have c3 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .B⟩ = some ⟨L, app [false] (app [false, true] R), .B⟩ := fun _ _ => rfl
  have h3 : steps ((c + 4) * 2) ⟨rep (c + 4) [true, false] (cons false (cons false (rep (a + 5) [true, false] (L)))), cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))))))))))))), .B⟩ = some ⟨cons false (cons false (rep (a + 5) [true, false] (L))), cons false (rep (c + 4) [false, true] (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank)))))))))))))))))), .B⟩ :=
    cross_l trans c3 (c + 4) (cons false (cons false (rep (a + 5) [true, false] (L)))) (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank)))))))))))))))))
  have h4 : steps 7 ⟨cons false (cons false (rep (a + 5) [true, false] (L))), cons false (rep (c + 4) [false, true] (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank)))))))))))))))))), .B⟩ = some ⟨cons false (cons false (cons true (rep (a + 5) [true, false] (L)))), rep (c + 4) [false, true] (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))))))))))))), .F⟩ := rfl
  have c5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .F⟩ = some ⟨app [] (app [false, true] L), R, .F⟩ := fun _ _ => rfl
  have h5 : steps ((c + 4) * 2) ⟨cons false (cons false (cons true (rep (a + 5) [true, false] (L)))), rep (c + 4) [false, true] (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))))))))))))), .F⟩ = some ⟨rep (c + 4) [false, true] (cons false (cons false (cons true (rep (a + 5) [true, false] (L))))), cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank)))))))))))))))), .F⟩ :=
    cross_r trans c5 (c + 4) (cons false (cons false (cons true (rep (a + 5) [true, false] (L))))) (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank)))))))))))))))))
  have h6 : steps 16 ⟨rep (c + 4) [false, true] (cons false (cons false (cons true (rep (a + 5) [true, false] (L))))), cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank)))))))))))))))), .F⟩ = some ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (rep (c + 4) [false, true] (cons false (cons false (cons true (rep (a + 5) [true, false] (L))))))))))))), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank)))))))), .F⟩ := rfl
  have h7 : steps 1 ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (rep (c + 4) [false, true] (cons false (cons false (cons true (rep (a + 5) [true, false] (L))))))))))))), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank)))))))), .F⟩ = some ⟨cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (rep (c + 4) [false, true] (cons false (cons false (cons true (rep (a + 5) [true, false] (L)))))))))))))), cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))), .A⟩ := rfl
  exact steps_congr trans (a := 16 + (16 + (5 + ((c + 4) * 2 + (7 + ((c + 4) * 2 + (16 + (1)))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (steps_seq trans h6 (h7))))))))


theorem birth_edge (a c : Nat) (L : Tape) :
    ∃ k, steps k ⟨cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons false (rep (c + 5) [true, false] (cons false (cons false (rep (a + 5) [true, false] (L))))))))))))))), cons true (cons true (blank)), .C⟩ = some ⟨U_R2 (HZ (cons false L) (a + 4) (c + 4) 1), cons true (cons false (cons true (cons false (cons true (cons false (cons true (blank))))))), .A⟩ := by
  have rot : ∀ (x y : Bool) (n : Nat) (t : Tape), cons x (rep n [y, x] t) = rep n [x, y] (cons x t) := by
    intro x y n t
    simpa using rep_rotate n [x] [y, x] [x, y] rfl t
  have pull : ∀ (x y : Bool) (n : Nat) (s : Tape), rep n [x, y] (cons x (cons y s)) = cons x (cons y (rep n [x, y] s)) :=
    fun x y n s => (rep_rotate n [x, y] [x, y] [x, y] rfl s).symm
  have hz : U_R2 (HZ (cons false L) (a + 4) (c + 4) 1) = cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (rep (c + 4) [false, true] (cons false (cons false (cons true (rep (a + 5) [true, false] (L)))))))))))))) := by
    have e : rep (a + 5) [true, false] L = cons true (rep (a + 4) [false, true] (cons false L)) := by
      rw [rot, pull]; simp only [rep_succ, app_cons, app_nil]
    rw [e]
    simp only [HZ, HZ0, U_R2, rep_succ, rep_zero, app_cons, app_nil]
  rw [hz]
  exact ⟨_, redge_gen a c L⟩

end H118323
