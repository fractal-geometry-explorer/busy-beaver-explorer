import SixLaw

/-!
# The overflow law with runs of 8 and 10 (14 December 2026)

`SixLaw.lean` covers overflows whose runs are 2, 4 or 6.  A run 8 (10) closes the current block of ones like a
run 4 and leaves two (three) blocks of a single 1 behind it: two (three) adjacent timers of −1 word.  On the sweep
back such a group does not just pass: the head turns right again into the part of the tape already swept, which
always starts `(110)^V 1 0 1` (every output of the sweep does), and rewrites that start to `(011)^V`.  On runs this
merges the first run 1 after the leading runs 2 with the run after it (`mrg`).  The generated lemmas
(`py/eightlaw_lean.py`) come in a `V = 0` and a `V = v + 1` form, for an inner and a first block, and after a last
block 2.  `overflow_law_runs8` gives the runs of the next left-end visit, `ovfF8 x`, for every overflow whose runs
are 2, 4, 6, 8 or 10.  (`py/listmap.py` has the same `ovfF8` and checks it against the machine.)
-/

namespace H99198

open TM

set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

/-- 2 blocks 1 and the inner block 3w+4 on their left, swept part starting 1 0 1 -/
theorem two_mid0 (w : Nat) (L Z : Tape) :
    steps (3 * w + 57) ⟨cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))), cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons true (Z)))))))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z)))))))))))))))))), .B⟩ := by
  have h0 : steps 53 ⟨cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))), cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons true (Z)))))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z))))))))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z))))))))))))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z)))))))))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (cons false (L))))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z)))))))))))))
  have h2 : steps 4 ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z)))))))))))))), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z)))))))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 53 + ((w) * 3 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- 2 blocks 1 and the inner block 3w+4 on their left, swept part starting (110)^(v+1) 1 0 1 -/
theorem two_midS (v w : Nat) (L Z : Tape) :
    steps (8 * v + 3 * w + 65) ⟨cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))), cons false (cons false (cons true (cons true (cons false (rep (v + 1) [true, true, false] (cons true (cons false (cons true (Z))))))))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))))))), .B⟩ := by
  have h0 : steps 42 ⟨cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))), cons false (cons false (cons true (cons true (cons false (rep (v + 1) [true, true, false] (cons true (cons false (cons true (Z))))))))), .B⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))), cons true (cons false (rep (v) [true, true, false] (cons true (cons false (cons true (Z)))))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))), cons true (cons false (rep (v) [true, true, false] (cons true (cons false (cons true (Z)))))), .D⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))), rep (v) [true, false, true] (cons true (cons false (cons true (cons false (cons true (Z)))))), .D⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (v) [true, true, false] (cons true (cons false (cons true (Z)))))) = rep (v) [true, false, true] (cons true (cons false (cons true (cons false (cons true (Z)))))) from
      rep_rotate (v) [true, false] [true, true, false] [true, false, true] rfl (cons true (cons false (cons true (Z))))]
  have c2 : ∀ L R : Tape, steps 5 ⟨app [] L, app [true, false, true] R, .D⟩ = some ⟨app [] (app [true, true, true] L), R, .D⟩ := fun _ _ => rfl
  have h2 : steps ((v) * 5) ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))), rep (v) [true, false, true] (cons true (cons false (cons true (cons false (cons true (Z)))))), .D⟩ = some ⟨rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))), cons true (cons false (cons true (cons false (cons true (Z))))), .D⟩ :=
    cross_r trans c2 (v) (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))) (cons true (cons false (cons true (cons false (cons true (Z))))))
  have h3 : steps 6 ⟨rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))), cons true (cons false (cons true (cons false (cons true (Z))))), .D⟩ = some ⟨cons true (cons true (rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ := rfl
  have h4 : steps 0 ⟨cons true (cons true (rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ = some ⟨rep (v) [true, true, true] (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ := by
    simp only [steps_zero, show cons true (cons true (rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))) = rep (v) [true, true, true] (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))) from
      rep_rotate (v) [true, true] [true, true, true] [true, true, true] rfl (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))))]
  have c5 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h5 : steps ((v) * 3) ⟨rep (v) [true, true, true] (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))))), cons true (rep (v) [true, true, false] (cons true (cons true (Z)))), .E⟩ :=
    cross_l trans c5 (v) (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))) (cons true (cons true (Z)))
  have h6 : steps 13 ⟨cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))))), cons true (rep (v) [true, true, false] (cons true (cons true (Z)))), .E⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z))))))))))))))))), .E⟩ := rfl
  have c7 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h7 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z))))))))))))))))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))), .E⟩ :=
    cross_l trans c7 (w) (cons true (cons true (cons true (cons false (L))))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))
  have h8 : steps 4 ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 42 + (0 + ((v) * 5 + (6 + (0 + ((v) * 3 + (13 + ((w) * 3 + (4))))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (steps_seq trans h6 (steps_seq trans h7 (h8)))))))))


/-- 2 blocks 1 and the inner block 3w+4 on their left, after the last block 2 -/
theorem two_midZ (w : Nat) (L : Tape) :
    steps (3 * w + 69) ⟨cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))))))), .B⟩ := by
  have h0 : steps 65 ⟨cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (cons false (L))))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))
  have h2 : steps 4 ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 65 + ((w) * 3 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- 2 blocks 1 and the first block 3w+4 on their left, swept part starting 1 0 1 -/
theorem two_first0 (w : Nat) (Z : Tape) :
    steps (3 * w + 68) ⟨cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))), cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons true (Z)))))))), .B⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z))))))))))))))))))), .E⟩ := by
  have h0 : steps 53 ⟨cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))), cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons true (Z)))))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z))))))))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z))))))))))))), .E⟩ = some ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z)))))))))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (blank)))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z)))))))))))))
  have h2 : steps 15 ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z)))))))))))))), .E⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (Z))))))))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 53 + ((w) * 3 + (15))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- 2 blocks 1 and the first block 3w+4 on their left, swept part starting (110)^(v+1) 1 0 1 -/
theorem two_firstS (v w : Nat) (Z : Tape) :
    steps (8 * v + 3 * w + 76) ⟨cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))), cons false (cons false (cons true (cons true (cons false (rep (v + 1) [true, true, false] (cons true (cons false (cons true (Z))))))))), .B⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z))))))))))))))))))))))), .E⟩ := by
  have h0 : steps 42 ⟨cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))), cons false (cons false (cons true (cons true (cons false (rep (v + 1) [true, true, false] (cons true (cons false (cons true (Z))))))))), .B⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))), cons true (cons false (rep (v) [true, true, false] (cons true (cons false (cons true (Z)))))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))), cons true (cons false (rep (v) [true, true, false] (cons true (cons false (cons true (Z)))))), .D⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))), rep (v) [true, false, true] (cons true (cons false (cons true (cons false (cons true (Z)))))), .D⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (v) [true, true, false] (cons true (cons false (cons true (Z)))))) = rep (v) [true, false, true] (cons true (cons false (cons true (cons false (cons true (Z)))))) from
      rep_rotate (v) [true, false] [true, true, false] [true, false, true] rfl (cons true (cons false (cons true (Z))))]
  have c2 : ∀ L R : Tape, steps 5 ⟨app [] L, app [true, false, true] R, .D⟩ = some ⟨app [] (app [true, true, true] L), R, .D⟩ := fun _ _ => rfl
  have h2 : steps ((v) * 5) ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))), rep (v) [true, false, true] (cons true (cons false (cons true (cons false (cons true (Z)))))), .D⟩ = some ⟨rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))), cons true (cons false (cons true (cons false (cons true (Z))))), .D⟩ :=
    cross_r trans c2 (v) (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))) (cons true (cons false (cons true (cons false (cons true (Z))))))
  have h3 : steps 6 ⟨rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))), cons true (cons false (cons true (cons false (cons true (Z))))), .D⟩ = some ⟨cons true (cons true (rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ := rfl
  have h4 : steps 0 ⟨cons true (cons true (rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ = some ⟨rep (v) [true, true, true] (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ := by
    simp only [steps_zero, show cons true (cons true (rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))) = rep (v) [true, true, true] (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))) from
      rep_rotate (v) [true, true] [true, true, true] [true, true, true] rfl (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))))]
  have c5 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h5 : steps ((v) * 3) ⟨rep (v) [true, true, true] (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))))), cons true (rep (v) [true, true, false] (cons true (cons true (Z)))), .E⟩ :=
    cross_l trans c5 (v) (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))) (cons true (cons true (Z)))
  have h6 : steps 13 ⟨cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))))), cons true (rep (v) [true, true, false] (cons true (cons true (Z)))), .E⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z))))))))))))))))), .E⟩ := rfl
  have c7 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h7 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z))))))))))))))))), .E⟩ = some ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))), .E⟩ :=
    cross_l trans c7 (w) (cons true (cons true (cons true (blank)))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))
  have h8 : steps 15 ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))), .E⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z))))))))))))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 42 + (0 + ((v) * 5 + (6 + (0 + ((v) * 3 + (13 + ((w) * 3 + (15))))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (steps_seq trans h6 (steps_seq trans h7 (h8)))))))))


/-- 2 blocks 1 and the first block 3w+4 on their left, after the last block 2 -/
theorem two_firstZ (w : Nat) :
    steps (3 * w + 80) ⟨cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))))))))), .E⟩ := by
  have h0 : steps 65 ⟨cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))), .E⟩ = some ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (blank)))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))
  have h2 : steps 15 ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))), .E⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 65 + ((w) * 3 + (15))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- 3 blocks 1 and the inner block 3w+4 on their left, swept part starting 1 0 1 -/
theorem three_mid0 (w : Nat) (L Z : Tape) :
    steps (3 * w + 87) ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))), cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons true (Z)))))))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z)))))))))))))))))))), .B⟩ := by
  have h0 : steps 83 ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))), cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons true (Z)))))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z))))))))))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z))))))))))))))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z)))))))))))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (cons false (L))))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z)))))))))))))))
  have h2 : steps 4 ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z)))))))))))))))), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z)))))))))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 83 + ((w) * 3 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- 3 blocks 1 and the inner block 3w+4 on their left, swept part starting (110)^(v+1) 1 0 1 -/
theorem three_midS (v w : Nat) (L Z : Tape) :
    steps (8 * v + 3 * w + 95) ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))), cons false (cons false (cons true (cons true (cons false (rep (v + 1) [true, true, false] (cons true (cons false (cons true (Z))))))))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))))))))), .B⟩ := by
  have h0 : steps 42 ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))), cons false (cons false (cons true (cons true (cons false (rep (v + 1) [true, true, false] (cons true (cons false (cons true (Z))))))))), .B⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))))), cons true (cons false (rep (v) [true, true, false] (cons true (cons false (cons true (Z)))))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))))), cons true (cons false (rep (v) [true, true, false] (cons true (cons false (cons true (Z)))))), .D⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))))), rep (v) [true, false, true] (cons true (cons false (cons true (cons false (cons true (Z)))))), .D⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (v) [true, true, false] (cons true (cons false (cons true (Z)))))) = rep (v) [true, false, true] (cons true (cons false (cons true (cons false (cons true (Z)))))) from
      rep_rotate (v) [true, false] [true, true, false] [true, false, true] rfl (cons true (cons false (cons true (Z))))]
  have c2 : ∀ L R : Tape, steps 5 ⟨app [] L, app [true, false, true] R, .D⟩ = some ⟨app [] (app [true, true, true] L), R, .D⟩ := fun _ _ => rfl
  have h2 : steps ((v) * 5) ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))))), rep (v) [true, false, true] (cons true (cons false (cons true (cons false (cons true (Z)))))), .D⟩ = some ⟨rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))), cons true (cons false (cons true (cons false (cons true (Z))))), .D⟩ :=
    cross_r trans c2 (v) (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))) (cons true (cons false (cons true (cons false (cons true (Z))))))
  have h3 : steps 6 ⟨rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))), cons true (cons false (cons true (cons false (cons true (Z))))), .D⟩ = some ⟨cons true (cons true (rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ := rfl
  have h4 : steps 0 ⟨cons true (cons true (rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ = some ⟨rep (v) [true, true, true] (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ := by
    simp only [steps_zero, show cons true (cons true (rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))))) = rep (v) [true, true, true] (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))))) from
      rep_rotate (v) [true, true] [true, true, true] [true, true, true] rfl (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))))))]
  have c5 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h5 : steps ((v) * 3) ⟨rep (v) [true, true, true] (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))))))), cons true (rep (v) [true, true, false] (cons true (cons true (Z)))), .E⟩ :=
    cross_l trans c5 (v) (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))))))))))))))))) (cons true (cons true (Z)))
  have h6 : steps 43 ⟨cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))))))))))), cons true (rep (v) [true, true, false] (cons true (cons true (Z)))), .E⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z))))))))))))))))))), .E⟩ := rfl
  have c7 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h7 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z))))))))))))))))))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))))), .E⟩ :=
    cross_l trans c7 (w) (cons true (cons true (cons true (cons false (L))))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))))
  have h8 : steps 4 ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))))), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 42 + (0 + ((v) * 5 + (6 + (0 + ((v) * 3 + (43 + ((w) * 3 + (4))))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (steps_seq trans h6 (steps_seq trans h7 (h8)))))))))


/-- 3 blocks 1 and the inner block 3w+4 on their left, after the last block 2 -/
theorem three_midZ (w : Nat) (L : Tape) :
    steps (3 * w + 107) ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))))))))))), .B⟩ := by
  have h0 : steps 103 ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (cons false (L))))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))))))
  have h2 : steps 4 ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))))))), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 103 + ((w) * 3 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- 3 blocks 1 and the first block 3w+4 on their left, swept part starting 1 0 1 -/
theorem three_first0 (w : Nat) (Z : Tape) :
    steps (3 * w + 98) ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))), cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons true (Z)))))))), .B⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z))))))))))))))))))))), .E⟩ := by
  have h0 : steps 83 ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))), cons false (cons false (cons true (cons true (cons false (cons true (cons false (cons true (Z)))))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z))))))))))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z))))))))))))))), .E⟩ = some ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z)))))))))))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (blank)))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z)))))))))))))))
  have h2 : steps 15 ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z)))))))))))))))), .E⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (Z))))))))))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 83 + ((w) * 3 + (15))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- 3 blocks 1 and the first block 3w+4 on their left, swept part starting (110)^(v+1) 1 0 1 -/
theorem three_firstS (v w : Nat) (Z : Tape) :
    steps (8 * v + 3 * w + 106) ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))), cons false (cons false (cons true (cons true (cons false (rep (v + 1) [true, true, false] (cons true (cons false (cons true (Z))))))))), .B⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z))))))))))))))))))))))))), .E⟩ := by
  have h0 : steps 42 ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))), cons false (cons false (cons true (cons true (cons false (rep (v + 1) [true, true, false] (cons true (cons false (cons true (Z))))))))), .B⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))))), cons true (cons false (rep (v) [true, true, false] (cons true (cons false (cons true (Z)))))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))))), cons true (cons false (rep (v) [true, true, false] (cons true (cons false (cons true (Z)))))), .D⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))))), rep (v) [true, false, true] (cons true (cons false (cons true (cons false (cons true (Z)))))), .D⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (v) [true, true, false] (cons true (cons false (cons true (Z)))))) = rep (v) [true, false, true] (cons true (cons false (cons true (cons false (cons true (Z)))))) from
      rep_rotate (v) [true, false] [true, true, false] [true, false, true] rfl (cons true (cons false (cons true (Z))))]
  have c2 : ∀ L R : Tape, steps 5 ⟨app [] L, app [true, false, true] R, .D⟩ = some ⟨app [] (app [true, true, true] L), R, .D⟩ := fun _ _ => rfl
  have h2 : steps ((v) * 5) ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))))), rep (v) [true, false, true] (cons true (cons false (cons true (cons false (cons true (Z)))))), .D⟩ = some ⟨rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))), cons true (cons false (cons true (cons false (cons true (Z))))), .D⟩ :=
    cross_r trans c2 (v) (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))) (cons true (cons false (cons true (cons false (cons true (Z))))))
  have h3 : steps 6 ⟨rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))), cons true (cons false (cons true (cons false (cons true (Z))))), .D⟩ = some ⟨cons true (cons true (rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ := rfl
  have h4 : steps 0 ⟨cons true (cons true (rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ = some ⟨rep (v) [true, true, true] (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ := by
    simp only [steps_zero, show cons true (cons true (rep (v) [true, true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))))) = rep (v) [true, true, true] (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))))) from
      rep_rotate (v) [true, true] [true, true, true] [true, true, true] rfl (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))))))]
  have c5 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h5 : steps ((v) * 3) ⟨rep (v) [true, true, true] (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))))), cons true (cons true (cons true (Z))), .E⟩ = some ⟨cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))))))), cons true (rep (v) [true, true, false] (cons true (cons true (Z)))), .E⟩ :=
    cross_l trans c5 (v) (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))))))))))))))))) (cons true (cons true (Z)))
  have h6 : steps 43 ⟨cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))))))))))), cons true (rep (v) [true, true, false] (cons true (cons true (Z)))), .E⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z))))))))))))))))))), .E⟩ := rfl
  have c7 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h7 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z))))))))))))))))))), .E⟩ = some ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))))), .E⟩ :=
    cross_l trans c7 (w) (cons true (cons true (cons true (blank)))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))))
  have h8 : steps 15 ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z)))))))))))))))))))), .E⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (v) [true, true, false] (cons true (cons true (Z))))))))))))))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 42 + (0 + ((v) * 5 + (6 + (0 + ((v) * 3 + (43 + ((w) * 3 + (15))))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (steps_seq trans h6 (steps_seq trans h7 (h8)))))))))


/-- 3 blocks 1 and the first block 3w+4 on their left, after the last block 2 -/
theorem three_firstZ (w : Nat) :
    steps (3 * w + 118) ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))))))))))), .E⟩ := by
  have h0 : steps 103 ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))))), .E⟩ = some ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (blank)))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))))))
  have h2 : steps 15 ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))))))), .E⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 103 + ((w) * 3 + (15))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-! ## Runs and the merge -/

/-- Merge the first run 1 after the leading runs 2 with the run after it. -/
def mrg : List Nat → List Nat
  | [] => []
  | r :: x => if r = 2 then 2 :: mrg x else if r = 1 then tailF x else r :: x

theorem mrg_eq (V k : Nat) (s : List Nat) :
    mrg (List.replicate V 2 ++ 1 :: (k + 1) :: s) = List.replicate V 2 ++ (k + 2) :: s := by
  induction V with
  | zero => simp [mrg, tailF]
  | succ V ih => simp [List.replicate_succ, mrg, ih]

/-- The swept part starts with runs 2, then a run 1, then a run of at least 1. -/
def Shp (r : List Nat) : Prop := ∃ V k s, r = List.replicate V 2 ++ 1 :: (k + 1) :: s

def midTwoL (w : Nat) (r : List Nat) : List Nat := List.replicate w 2 ++ [1, 2, 2, 1] ++ mrg r

def midThreeL (w : Nat) (r : List Nat) : List Nat := List.replicate w 2 ++ [1, 2, 2, 2] ++ tailF (mrg r)

theorem runs_app (a b : List Nat) : runs (a ++ b) = runsT a (runs b) := runsT_append a b blank

theorem runs_cons (a : Nat) (l : List Nat) : runs (a :: l) = run a (runs l) := rfl

/-! ## Groups -/

/-- A group of the overflow tape: an ordinary block `3w+4` (`n`), or one (`o`), two (`t`) or three (`h`) blocks 1
with the block `3w+4` on their left. -/
inductive G8
  | n (w : Nat)
  | o (w : Nat)
  | t (w : Nat)
  | h (w : Nat)

/-- The cells of a group, nearest the head first, in front of `X`. -/
def pre8 : G8 → Tape → Tape
  | .n w, X => ones (3 * w + 4) X
  | .o w, X => cons true (cons false (ones (3 * w + 4) X))
  | .t w, X => cons true (cons false (cons true (cons false (ones (3 * w + 4) X))))
  | .h w, X => cons true (cons false (cons true (cons false (cons true (cons false (ones (3 * w + 4) X))))))

/-- The groups after a 0, on blank tape. -/
def tl8 : List G8 → Tape
  | [] => blank
  | g :: gs => cons false (pre8 g (tl8 gs))

def midGL8 : G8 → List Nat → List Nat
  | .n w, r => midOutL w r
  | .o w, r => midOneL w r
  | .t w, r => midTwoL w r
  | .h w, r => midThreeL w r

def sweepGL8 : G8 → List G8 → List Nat → List Nat
  | g, [], r => [1, 1] ++ tailF (midGL8 g r)
  | g, h :: hs, r => sweepGL8 h hs (midGL8 g r)

theorem shp_mid (g : G8) (r : List Nat) : Shp (midGL8 g r) := by
  cases g with
  | n w => exact ⟨w, 0, tailF r, by simp [midGL8, midOutL]⟩
  | o w => exact ⟨w, 1, tailF (tailF r), by simp [midGL8, midOneL]⟩
  | t w => exact ⟨w, 1, [2, 1] ++ mrg r, by simp [midGL8, midTwoL]⟩
  | h w => exact ⟨w, 1, [2, 2] ++ tailF (mrg r), by simp [midGL8, midThreeL]⟩

theorem mid8 (g : G8) (L : Tape) (r : List Nat) (hr : Shp r) :
    ∃ n, steps n ⟨pre8 g (cons false L), ctx (runs r), .B⟩ = some ⟨L, ctx (runs (midGL8 g r)), .B⟩ := by
  cases g with
  | n w => exact ⟨_, (midOut_eq w r) ▸ mid_block w L (runs r)⟩
  | o w => exact ⟨_, (midOne_eq w r) ▸ mid_one w L (runs r)⟩
  | t w =>
    obtain ⟨V, k, s, rfl⟩ := hr
    show ∃ n, steps n ⟨cons true (cons false (cons true (cons false (ones (3 * w + 4) (cons false L))))), _, .B⟩ = _
    rw [ones4]
    simp only [midGL8, midTwoL, midThreeL, mrg_eq]
    cases V with
    | zero =>
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append, tailF, List.append_assoc, runs_app, runs_cons, ← rep_pairs]
      exact ⟨_, two_mid0 w L (ones k (cons false (runs s)))⟩
    | succ v =>
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append, tailF, List.append_assoc, runs_app, runs_cons, ← rep_pairs]
      exact ⟨_, two_midS v w L (ones k (cons false (runs s)))⟩
  | h w =>
    obtain ⟨V, k, s, rfl⟩ := hr
    show ∃ n, steps n ⟨cons true (cons false (cons true (cons false (cons true (cons false (ones (3 * w + 4)
      (cons false L))))))), _, .B⟩ = _
    rw [ones4]
    simp only [midGL8, midTwoL, midThreeL, mrg_eq]
    cases V with
    | zero =>
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append, tailF, List.append_assoc, runs_app, runs_cons, ← rep_pairs]
      exact ⟨_, three_mid0 w L (ones k (cons false (runs s)))⟩
    | succ v =>
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append, tailF, List.append_assoc, runs_app, runs_cons, ← rep_pairs]
      exact ⟨_, three_midS v w L (ones k (cons false (runs s)))⟩

theorem first8 (g : G8) (r : List Nat) (hr : Shp r) :
    ∃ n, steps n ⟨pre8 g blank, ctx (runs r), .B⟩ = some ⟨blank, cons false (runs ([1, 1] ++ tailF (midGL8 g r))), .E⟩ := by
  cases g with
  | n w => exact ⟨_, (firstOut_eq w r) ▸ first_block w (runs r)⟩
  | o w =>
    have e : firstOne w (runs r) = runs ([1, 1] ++ tailF (midOneL w r)) := firstG_eq (.o w) r
    exact ⟨_, e ▸ first_one w (runs r)⟩
  | t w =>
    obtain ⟨V, k, s, rfl⟩ := hr
    rw [← pre11]
    show ∃ n, steps n ⟨cons true (cons false (cons true (cons false (ones (3 * w + 4) blank)))), _, .B⟩ = _
    rw [ones4]
    simp only [midGL8, midTwoL, midThreeL, mrg_eq]
    cases V with
    | zero =>
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append, tailF, List.append_assoc, runs_app, runs_cons, ← rep_pairs]
      exact ⟨_, two_first0 w (ones k (cons false (runs s)))⟩
    | succ v =>
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append, tailF, List.append_assoc, runs_app, runs_cons, ← rep_pairs]
      exact ⟨_, two_firstS v w (ones k (cons false (runs s)))⟩
  | h w =>
    obtain ⟨V, k, s, rfl⟩ := hr
    rw [← pre11]
    show ∃ n, steps n ⟨cons true (cons false (cons true (cons false (cons true (cons false (ones (3 * w + 4)
      blank)))))), _, .B⟩ = _
    rw [ones4]
    simp only [midGL8, midTwoL, midThreeL, mrg_eq]
    cases V with
    | zero =>
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append, tailF, List.append_assoc, runs_app, runs_cons, ← rep_pairs]
      exact ⟨_, three_first0 w (ones k (cons false (runs s)))⟩
    | succ v =>
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append, tailF, List.append_assoc, runs_app, runs_cons, ← rep_pairs]
      exact ⟨_, three_firstS v w (ones k (cons false (runs s)))⟩

theorem sweep8 : ∀ (gs : List G8) (g : G8) (r : List Nat), Shp r →
    ∃ n, steps n ⟨pre8 g (tl8 gs), ctx (runs r), .B⟩ = some ⟨blank, cons false (runs (sweepGL8 g gs r)), .E⟩ := by
  intro gs
  induction gs with
  | nil => intro g r hr; exact first8 g r hr
  | cons h hs ih =>
    intro g r hr
    obtain ⟨n1, h1⟩ := mid8 g (pre8 h (tl8 hs)) r hr
    obtain ⟨n2, h2⟩ := ih h (midGL8 g r) (shp_mid g r)
    exact ⟨_, steps_seq trans h1 h2⟩

/-! ## After the last block -/

def wt8 : G8 → Nat
  | .n w => w
  | .o w => w
  | .t w => w
  | .h w => w

/-- What the group next to a last block 2 leaves after the weight's runs 2. -/
def zb8 : G8 → List Nat
  | .n _ => [1, 2, 1]
  | .o _ => [1, 2, 2, 1]
  | .t _ => [1, 2, 2, 2, 1]
  | .h _ => [1, 2, 2, 2, 2, 1]

theorem runs_o1 : cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false
    (cons true blank)))))))) = runs [1, 2, 2, 1] := by
  show _ = cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true
    (cons false blank)))))))))
  rw [cons_false_blank]

theorem runs_t1 : cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true
    (cons true (cons false (cons true blank))))))))))) = runs [1, 2, 2, 2, 1] := by
  show _ = cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true
    (cons true (cons false (cons true (cons false blank))))))))))))
  rw [cons_false_blank]

theorem runs_h1 : cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true
    (cons true (cons false (cons true (cons true (cons false (cons true blank)))))))))))))) =
    runs [1, 2, 2, 2, 2, 1] := by
  show _ = cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true
    (cons true (cons false (cons true (cons true (cons false (cons true (cons false blank)))))))))))))))
  rw [cons_false_blank]

/-- The context right of the head after a last block 2. -/
theorem midZ8 (g : G8) (L : Tape) :
    ∃ n, steps n ⟨pre8 g (cons false L), ctxZ, .B⟩ = some ⟨L, ctx (runs (List.replicate (wt8 g) 2 ++ zb8 g)), .B⟩ := by
  cases g with
  | n w => show ∃ n, steps n ⟨ones (3 * w + 4) (cons false L), _, .B⟩ = _; simp only [wt8, zb8, runs_app, ← rep_pairs, ← runs_121, ← runs_o1, ← runs_t1, ← runs_h1]; rw [ones4]; exact ⟨_, ovf_mid_z w L⟩
  | o w =>
    show ∃ n, steps n ⟨cons true (cons false (ones (3 * w + 4) (cons false L))), _, .B⟩ = _
    simp only [wt8, zb8, runs_app, ← rep_pairs, ← runs_121, ← runs_o1, ← runs_t1, ← runs_h1]; rw [ones4]; exact ⟨_, one_mid_z w L⟩
  | t w =>
    show ∃ n, steps n ⟨cons true (cons false (cons true (cons false (ones (3 * w + 4) (cons false L))))), _, .B⟩ = _
    simp only [wt8, zb8, runs_app, ← rep_pairs, ← runs_121, ← runs_o1, ← runs_t1, ← runs_h1]; rw [ones4]; exact ⟨_, two_midZ w L⟩
  | h w =>
    show ∃ n, steps n ⟨cons true (cons false (cons true (cons false (cons true (cons false (ones (3 * w + 4)
      (cons false L))))))), _, .B⟩ = _
    simp only [wt8, zb8, runs_app, ← rep_pairs, ← runs_121, ← runs_o1, ← runs_t1, ← runs_h1]; rw [ones4]; exact ⟨_, three_midZ w L⟩

theorem firstZ8 (g : G8) :
    ∃ n, steps n ⟨pre8 g blank, ctxZ, .B⟩ =
      some ⟨blank, cons false (runs ([1, 1] ++ tailF (List.replicate (wt8 g) 2 ++ zb8 g))), .E⟩ := by
  rw [← pre11]
  cases g with
  | n w => show ∃ n, steps n ⟨ones (3 * w + 4) blank, _, .B⟩ = _; simp only [wt8, zb8, runs_app, ← rep_pairs, ← runs_121, ← runs_o1, ← runs_t1, ← runs_h1]; rw [ones4]; exact ⟨_, ovf_first_z w⟩
  | o w =>
    show ∃ n, steps n ⟨cons true (cons false (ones (3 * w + 4) blank)), _, .B⟩ = _
    simp only [wt8, zb8, runs_app, ← rep_pairs, ← runs_121, ← runs_o1, ← runs_t1, ← runs_h1]; rw [ones4]; exact ⟨_, one_first_z w⟩
  | t w =>
    show ∃ n, steps n ⟨cons true (cons false (cons true (cons false (ones (3 * w + 4) blank)))), _, .B⟩ = _
    simp only [wt8, zb8, runs_app, ← rep_pairs, ← runs_121, ← runs_o1, ← runs_t1, ← runs_h1]; rw [ones4]; exact ⟨_, two_firstZ w⟩
  | h w =>
    show ∃ n, steps n ⟨cons true (cons false (cons true (cons false (cons true (cons false (ones (3 * w + 4)
      blank)))))), _, .B⟩ = _
    simp only [wt8, zb8, runs_app, ← rep_pairs, ← runs_121, ← runs_o1, ← runs_t1, ← runs_h1]; rw [ones4]; exact ⟨_, three_firstZ w⟩

theorem shp_zb8 (g : G8) : Shp (List.replicate (wt8 g) 2 ++ zb8 g) := by
  cases g with
  | n w => exact ⟨w, 1, [1], rfl⟩
  | o w => exact ⟨w, 1, [2, 1], rfl⟩
  | t w => exact ⟨w, 1, [2, 2, 1], rfl⟩
  | h w => exact ⟨w, 1, [2, 2, 2, 1], rfl⟩

/-! ## The overflow -/

/-- The tape left of the head after the forward pass: the current block `3a+2`, then the groups. -/
def tapeG8 (a : Nat) (gs : List G8) : Tape := ones (3 * a + 2) (tl8 gs)

/-- The runs after an overflow with runs 2 to 10, from the forward pass's shape. -/
def ovfLG8 : Nat → List G8 → List Nat
  | a, [] => ovfL a []
  | 0, [g] => [1, 1] ++ tailF (List.replicate (wt8 g) 2 ++ zb8 g)
  | 0, g :: h :: hs => sweepGL8 h hs (List.replicate (wt8 g) 2 ++ zb8 g)
  | a + 1, g :: gs => sweepGL8 g gs (List.replicate a 2 ++ [1, 1])

theorem ovf8 (a : Nat) (gs : List G8) :
    ∃ n, steps n ⟨tapeG8 a gs, blank, .C⟩ = some ⟨blank, cons false (runs (ovfLG8 a gs)), .E⟩ := by
  match a, gs with
  | a, [] =>
    obtain ⟨n, h⟩ := ovf_blocks a []
    rw [ovfOut_eq] at h
    exact ⟨n, h⟩
  | 0, [g] =>
    obtain ⟨n2, h2⟩ := firstZ8 g
    exact ⟨_, steps_seq trans (ovf_last_zero _) h2⟩
  | 0, g :: h :: hs =>
    obtain ⟨n2, h2⟩ := midZ8 g (pre8 h (tl8 hs))
    obtain ⟨n3, h3⟩ := sweep8 hs h _ (shp_zb8 g)
    exact ⟨_, steps_seq trans (ovf_last_zero _) (steps_seq trans h2 h3)⟩
  | a + 1, g :: gs =>
    have e : tapeG8 (a + 1) (g :: gs) = cons true (cons true (rep a [true, true, true]
        (cons true (cons true (cons true (cons false (pre8 g (tl8 gs)))))))) := by
      show ones (3 * (a + 1) + 2) _ = _
      rw [show 3 * (a + 1) + 2 = 3 * a + 5 by omega, ones5]; rfl
    rw [e]
    have h1 := ovf_last_succ a (pre8 g (tl8 gs))
    rw [runs_11, rep_pairs, ← runs_app] at h1
    have h1' : steps _ _ = some ⟨pre8 g (tl8 gs), ctx (runs (List.replicate a 2 ++ [1, 1])), .B⟩ := h1
    obtain ⟨n2, h2⟩ := sweep8 gs g (List.replicate a 2 ++ [1, 1]) ⟨a, 0, [], rfl⟩
    have e2 : ovfLG8 (a + 1) (g :: gs) = sweepGL8 g gs (List.replicate a 2 ++ [1, 1]) := by simp only [ovfLG8]
    rw [e2]
    exact ⟨_, steps_seq trans h1' h2⟩

/-! ## The forward pass over runs 2 to 10 -/

def shape8 : List Nat → Nat × List G8 → Nat × List G8
  | [], s => s
  | r :: x, (a, gs) =>
    if r = 2 then shape8 x (a + 1, gs) else if r = 4 then shape8 x (0, .n a :: gs)
    else if r = 6 then shape8 x (0, .o a :: gs) else if r = 8 then shape8 x (0, .t a :: gs)
    else shape8 x (0, .h a :: gs)

theorem img8 : ∀ (x : List Nat) (a : Nat) (gs : List G8),
    (∀ r ∈ x, r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10) →
    imgL x (tapeG8 a gs) = tapeG8 (shape8 x (a, gs)).1 (shape8 x (a, gs)).2 := by
  intro x
  induction x with
  | nil => intro a gs _; rfl
  | cons r x ih =>
    intro a gs h
    have hr := h r (by simp)
    have hx : ∀ r ∈ x, r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 := fun r' h' => h r' (by simp [h'])
    have e2 : ∀ T, ones 2 (ones (3 * a + 2) T) = ones (3 * a + 4) T := fun T => by
      rw [← ones_add, show 2 + (3 * a + 2) = 3 * a + 4 by omega]
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · simp only [imgL, shape8, ite_true]
      rw [← ih (a + 1) gs hx]; congr 1
    · simp only [imgL, shape8, show (4 = 2) = False by decide, ite_false, ite_true]
      rw [← ih 0 (.n a :: gs) hx]; congr 1
    · simp only [imgL, shape8, show (6 = 2) = False by decide, show (6 = 4) = False by decide, ite_false, ite_true]
      rw [← ih 0 (.o a :: gs) hx]; congr 1
    · simp only [imgL, shape8, show (8 = 2) = False by decide, show (8 = 4) = False by decide,
        show (8 = 6) = False by decide, ite_false, ite_true]
      rw [← ih 0 (.t a :: gs) hx]; congr 1
    · simp only [imgL, shape8, show (10 = 2) = False by decide, show (10 = 4) = False by decide,
        show (10 = 6) = False by decide, show (10 = 8) = False by decide, ite_false]
      rw [← ih 0 (.h a :: gs) hx]; congr 1

/-- The runs of the left-end visit after an overflow whose runs are 2, 4, 6, 8 or 10. -/
def ovfF8 (x : List Nat) : List Nat := ovfLG8 (shape8 x (0, [])).1 (shape8 x (0, [])).2

/-- **The overflow law with runs of 8 and 10.** From a left-end visit whose runs are 2, 4, 6, 8 or 10, the machine
reaches the left-end visit with the runs `ovfF8 x`. -/
theorem overflow_law_runs8 (x : List Nat) (h : ∀ r ∈ x, r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10) :
    ∃ n, steps (n + 1) (lv x) = some (lv (ovfF8 x)) := by
  have hpos : ∀ r ∈ x, 0 < r ∧ r % 2 = 0 := fun r hr => by rcases h r hr with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨n1, h1⟩ := overflow_reached x hpos
  have e : imgL x (cons true (cons true blank)) = tapeG8 (shape8 x (0, [])).1 (shape8 x (0, [])).2 :=
    img8 x 0 [] h
  rw [e] at h1
  obtain ⟨n2, h2⟩ := ovf8 (shape8 x (0, [])).1 (shape8 x (0, [])).2
  exact ⟨n1 + n2, steps_congr trans (a := (n1 + 1) + n2) (by omega) (steps_seq trans h1 h2)⟩

end H99198
