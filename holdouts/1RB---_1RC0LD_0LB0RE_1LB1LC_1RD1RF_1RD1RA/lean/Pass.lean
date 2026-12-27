import MainLoop

/-!
# The rounds of a pass, with any tape on the left

The trips and the second-phase steps of `MainLoop.lean` do not depend on what lies left of the block of 1s they
build or use up.  Stated for any tape `L` there, they also cover the nested passes of the transition phases, where a
second block of 1s is built while the first one waits further left.
-/

set_option maxRecDepth 100000

namespace H68492

open TM

theorem tripL (n : Nat) (L X : Tape) :
    steps (6 * n + 15) ⟨rep (n + 3) [true, false] (cons false (L)), cons false (cons false (cons true (cons false (cons true (cons true (cons false (X))))))), .F⟩ = some ⟨rep (n) [true, false] (cons true (cons false (cons false (cons true (L))))), cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X)))))))))), .F⟩ := by
  have h0 : steps 6 ⟨rep (n + 3) [true, false] (cons false (L)), cons false (cons false (cons true (cons false (cons true (cons true (cons false (X))))))), .F⟩ = some ⟨rep (n + 1) [true, false] (cons false (L)), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X))))))))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((n + 1) * 2) ⟨rep (n + 1) [true, false] (cons false (L)), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X))))))))))), .D⟩ = some ⟨cons false (L), cons false (rep (n + 1) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X)))))))))))), .D⟩ :=
    g1 (n + 1) (cons false (L)) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X)))))))))))
  have h2 : steps 7 ⟨cons false (L), cons false (rep (n + 1) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X)))))))))))), .D⟩ = some ⟨cons true (cons false (cons false (cons true (L)))), rep (n) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X))))))))))), .F⟩ := rfl
  have c3 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true] R, .F⟩ = some ⟨app [] (app [true, false] L), R, .F⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [false, true] R, .F⟩ = some ⟨(rep n [true, false] L), R, .F⟩ := fun n => cross_r trans c3 n
  have h3 : steps ((n) * 4) ⟨cons true (cons false (cons false (cons true (L)))), rep (n) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X))))))))))), .F⟩ = some ⟨rep (n) [true, false] (cons true (cons false (cons false (cons true (L))))), cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X)))))))))), .F⟩ :=
    g3 (n) (cons true (cons false (cons false (cons true (L))))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X)))))))))))
  exact steps_congr trans (a := 6 + ((n + 1) * 2 + (7 + ((n) * 4)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

theorem uiterL (M : Nat) (L W : Tape) :
    steps (6 * M + 21) ⟨cons false (cons true (cons true (cons true (L)))), cons true (rep (M + 2) [false, true] (cons false (cons false (cons true (cons false (W)))))), .E⟩ = some ⟨cons false (L), cons true (cons false (cons true (cons false (cons true (rep (M) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))))))), .E⟩ := by
  have h0 : steps 1 ⟨cons false (cons true (cons true (cons true (L)))), cons true (rep (M + 2) [false, true] (cons false (cons false (cons true (cons false (W)))))), .E⟩ = some ⟨cons true (cons false (cons true (cons true (cons true (L))))), rep (M + 2) [false, true] (cons false (cons false (cons true (cons false (W))))), .F⟩ := rfl
  have c1 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true] R, .F⟩ = some ⟨app [] (app [true, false] L), R, .F⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [false, true] R, .F⟩ = some ⟨(rep n [true, false] L), R, .F⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((M + 2) * 4) ⟨cons true (cons false (cons true (cons true (cons true (L))))), rep (M + 2) [false, true] (cons false (cons false (cons true (cons false (W))))), .F⟩ = some ⟨rep (M + 2) [true, false] (cons true (cons false (cons true (cons true (cons true (L)))))), cons false (cons false (cons true (cons false (W)))), .F⟩ :=
    g1 (M + 2) (cons true (cons false (cons true (cons true (cons true (L)))))) (cons false (cons false (cons true (cons false (W)))))
  have h2 : steps 6 ⟨rep (M + 2) [true, false] (cons true (cons false (cons true (cons true (cons true (L)))))), cons false (cons false (cons true (cons false (W)))), .F⟩ = some ⟨rep (M) [true, false] (cons true (cons false (cons true (cons true (cons true (L)))))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W)))))))), .D⟩ := rfl
  have c3 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((M) * 2) ⟨rep (M) [true, false] (cons true (cons false (cons true (cons true (cons true (L)))))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W)))))))), .D⟩ = some ⟨cons true (cons false (cons true (cons true (cons true (L))))), cons false (rep (M) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))), .D⟩ :=
    g3 (M) (cons true (cons false (cons true (cons true (cons true (L)))))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))
  have h4 : steps 6 ⟨cons true (cons false (cons true (cons true (cons true (L))))), cons false (rep (M) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))), .D⟩ = some ⟨cons false (L), cons true (cons false (cons true (cons false (cons true (rep (M) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 1 + ((M + 2) * 4 + (6 + ((M) * 2 + (6))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- **`j` trips, any left tape**: `L 0 a^(n+2j+1) F> P X` reaches `L 1^j 0 a^(n+1) F> P (b^j X)`. -/
theorem tripsL (j : Nat) : ∀ (n : Nat) (L X : Tape), ∃ t,
    steps t ⟨rep (n + 2 * j + 1) [true, false] (cons false L), P X, .F⟩ =
      some ⟨rep (n + 1) [true, false] (cons false (rep j [true] L)), P (rep j [true, true, false] X), .F⟩ := by
  induction j with
  | zero => intro n L X; exact ⟨0, rfl⟩
  | succ j ih =>
    intro n L X
    have h1 := tripL (n + 2 * j) L X
    obtain ⟨t, ht⟩ := ih n (cons true L) (cons true (cons true (cons false X)))
    have e2 : rep (n + 2 * j) [true, false] (cons true (cons false (cons false (cons true L)))) =
        rep (n + 2 * j + 1) [true, false] (cons false (cons true L)) := by
      rw [← rep_app_comm]; rfl
    have e3 : rep j [true, true, false] (cons true (cons true (cons false X))) = rep (j + 1) [true, true, false] X := by
      rw [← rep_app_comm]; rfl
    have e4 : rep j [true] (cons true L) = rep (j + 1) [true] L := by
      rw [← rep_app_comm]; rfl
    rw [e2] at h1
    rw [e3, e4] at ht
    rw [show n + 2 * (j + 1) + 1 = n + 2 * j + 3 by omega]
    exact ⟨_, steps_seq trans h1 ht⟩

/-- **`i` second-phase steps, any left tape**: `L 1^(3i) 0 E> 1 a^(M+2) Q W` reaches `L 0 E> 1 a^(M+2) Q (b^i W)`. -/
theorem uitersL (i : Nat) : ∀ (M : Nat) (L W : Tape), ∃ t,
    steps t ⟨cons false (rep (3 * i) [true] L), cons true (rep (M + 2) [false, true] (Q W)), .E⟩ =
      some ⟨cons false L, cons true (rep (M + 2) [false, true] (Q (rep i [true, true, false] W))), .E⟩ := by
  induction i with
  | zero => intro M L W; exact ⟨0, rfl⟩
  | succ i ih =>
    intro M L W
    have h1 := uiterL M (rep (3 * i) [true] L) W
    obtain ⟨t, ht⟩ := ih M L (cons true (cons true (cons false W)))
    have e3 : rep i [true, true, false] (cons true (cons true (cons false W))) = rep (i + 1) [true, true, false] W := by
      rw [← rep_app_comm]; rfl
    rw [e3] at ht
    have e1 : cons false (rep (3 * (i + 1)) [true] L) = cons false (cons true (cons true (cons true (rep (3 * i) [true] L)))) := by
      rw [show 3 * (i + 1) = 3 + 3 * i by omega, rep_add 3 (3 * i)]; rfl
    rw [e1]
    exact ⟨_, steps_seq trans h1 ht⟩

end H68492
