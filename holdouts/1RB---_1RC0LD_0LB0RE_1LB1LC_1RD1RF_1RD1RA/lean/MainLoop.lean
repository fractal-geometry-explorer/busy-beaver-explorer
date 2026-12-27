import Machine

/-!
# The main loop, piece by piece (work in progress)

Pieces of the main loop `B>0 0 a^x 0 a b^y a^z 0 a b^c 1 -> (x+6, y+1, z-2, c)` (a = `10`, b = `110`).

* `trip`: one trip of the first phase.  Going right the head turns two words `a` next to it into a word `b` on the
  other side and walks back to the left end, where one more 1 is left: `1^k 0 a^(n+3) F> 0 0 1 0 1 1 0 X` becomes
  `1^(k+1) 0 a^(n+1) F> 0 0 1 0 1 1 0 b X` (in tape order; the left tape is written away from the head).
* `trips`: `j` trips at once, by induction.
* `bwalk`: the phase after the trips: going right the head rewrites ten words `b` into fifteen words `a`.
-/

set_option maxRecDepth 100000

namespace H68492

open TM

theorem trip (k n : Nat) (X : Tape) :
    steps (6 * n + 15) ⟨rep (n + 3) [true, false] (cons false (rep (k) [true] (blank))), cons false (cons false (cons true (cons false (cons true (cons true (cons false (X))))))), .F⟩ = some ⟨rep (n) [true, false] (cons true (cons false (cons false (cons true (rep (k) [true] (blank)))))), cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X)))))))))), .F⟩ := by
  have h0 : steps 6 ⟨rep (n + 3) [true, false] (cons false (rep (k) [true] (blank))), cons false (cons false (cons true (cons false (cons true (cons true (cons false (X))))))), .F⟩ = some ⟨rep (n + 1) [true, false] (cons false (rep (k) [true] (blank))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X))))))))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((n + 1) * 2) ⟨rep (n + 1) [true, false] (cons false (rep (k) [true] (blank))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X))))))))))), .D⟩ = some ⟨cons false (rep (k) [true] (blank)), cons false (rep (n + 1) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X)))))))))))), .D⟩ :=
    g1 (n + 1) (cons false (rep (k) [true] (blank))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X)))))))))))
  have h2 : steps 7 ⟨cons false (rep (k) [true] (blank)), cons false (rep (n + 1) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X)))))))))))), .D⟩ = some ⟨cons true (cons false (cons false (cons true (rep (k) [true] (blank))))), rep (n) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X))))))))))), .F⟩ := rfl
  have c3 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true] R, .F⟩ = some ⟨app [] (app [true, false] L), R, .F⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [false, true] R, .F⟩ = some ⟨(rep n [true, false] L), R, .F⟩ := fun n => cross_r trans c3 n
  have h3 : steps ((n) * 4) ⟨cons true (cons false (cons false (cons true (rep (k) [true] (blank))))), rep (n) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X))))))))))), .F⟩ = some ⟨rep (n) [true, false] (cons true (cons false (cons false (cons true (rep (k) [true] (blank)))))), cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X)))))))))), .F⟩ :=
    g3 (n) (cons true (cons false (cons false (cons true (rep (k) [true] (blank)))))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (X)))))))))))
  exact steps_congr trans (a := 6 + ((n + 1) * 2 + (7 + ((n) * 4)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

theorem bwalk (n : Nat) (L R : Tape) :
    steps (70 * n + 5) ⟨L, cons false (cons true (cons false (rep (n) [true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false] (R)))), .F⟩ = some ⟨cons true (rep (n) [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false] (cons true (cons false (L)))), R, .D⟩ := by
  have h0 : steps 5 ⟨L, cons false (cons true (cons false (rep (n) [true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false] (R)))), .F⟩ = some ⟨cons true (cons true (cons false (L))), rep (n) [true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false] (R), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 70 ⟨app [true] L, app [true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false] R, .D⟩ = some ⟨app [true] (app [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false] L), R, .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 70) ⟨(cons true (L)), rep n [true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false] R, .D⟩ = some ⟨(cons true (rep n [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false] L)), R, .D⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((n) * 70) ⟨cons true (cons true (cons false (L))), rep (n) [true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false] (R), .D⟩ = some ⟨cons true (rep (n) [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false] (cons true (cons false (L)))), R, .D⟩ :=
    g1 (n) (cons true (cons false (L))) (R)
  exact steps_congr trans (a := 5 + ((n) * 70)) (by omega) (steps_seq trans h0 (h1))

/-- The right part of a trip configuration: `0 0 1 0 1 1 0 X`. -/
def P (X : Tape) : Tape :=
  cons false (cons false (cons true (cons false (cons true (cons true (cons false X))))))

/-- **`j` trips**: `1^k 0 a^(n+2j+1) F> P X` reaches `1^(k+j) 0 a^(n+1) F> P (b^j X)`. -/
theorem trips (j : Nat) : ∀ (n k : Nat) (X : Tape), ∃ t,
    steps t ⟨rep (n + 2 * j + 1) [true, false] (cons false (rep k [true] blank)), P X, .F⟩ =
      some ⟨rep (n + 1) [true, false] (cons false (rep (k + j) [true] blank)), P (rep j [true, true, false] X), .F⟩ := by
  induction j with
  | zero => intro n k X; exact ⟨0, rfl⟩
  | succ j ih =>
    intro n k X
    have h1 := trip k (n + 2 * j) X
    obtain ⟨t, ht⟩ := ih n (k + 1) (cons true (cons true (cons false X)))
    have e1 : n + 2 * (j + 1) + 1 = n + 2 * j + 3 := by omega
    have e2 : rep (n + 2 * j) [true, false] (cons true (cons false (cons false (cons true (rep k [true] blank))))) =
        rep (n + 2 * j + 1) [true, false] (cons false (rep (k + 1) [true] blank)) := by
      rw [← rep_app_comm]; rfl
    have e3 : rep j [true, true, false] (cons true (cons true (cons false X))) = rep (j + 1) [true, true, false] X := by
      rw [← rep_app_comm]; rfl
    refine ⟨(6 * (n + 2 * j) + 15) + t, ?_⟩
    rw [e1]
    have h1' : steps (6 * (n + 2 * j) + 15) ⟨rep (n + 2 * j + 3) [true, false] (cons false (rep k [true] blank)), P X, .F⟩ =
        some ⟨rep (n + 2 * j + 1) [true, false] (cons false (rep (k + 1) [true] blank)), P (cons true (cons true (cons false X))), .F⟩ := by
      rw [← e2]; exact h1
    have := steps_seq trans h1' ht
    rw [e3, show k + 1 + j = k + (j + 1) by omega] at this
    exact this


theorem uiter (M k : Nat) (W : Tape) :
    steps (6 * M + 21) ⟨cons false (rep (k + 3) [true] (blank)), cons true (rep (M + 2) [false, true] (cons false (cons false (cons true (cons false (W)))))), .E⟩ = some ⟨cons false (rep (k) [true] (blank)), cons true (cons false (cons true (cons false (cons true (rep (M) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))))))), .E⟩ := by
  have h0 : steps 1 ⟨cons false (rep (k + 3) [true] (blank)), cons true (rep (M + 2) [false, true] (cons false (cons false (cons true (cons false (W)))))), .E⟩ = some ⟨cons true (cons false (rep (k + 3) [true] (blank))), rep (M + 2) [false, true] (cons false (cons false (cons true (cons false (W))))), .F⟩ := rfl
  have c1 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true] R, .F⟩ = some ⟨app [] (app [true, false] L), R, .F⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [false, true] R, .F⟩ = some ⟨(rep n [true, false] L), R, .F⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((M + 2) * 4) ⟨cons true (cons false (rep (k + 3) [true] (blank))), rep (M + 2) [false, true] (cons false (cons false (cons true (cons false (W))))), .F⟩ = some ⟨rep (M + 2) [true, false] (cons true (cons false (rep (k + 3) [true] (blank)))), cons false (cons false (cons true (cons false (W)))), .F⟩ :=
    g1 (M + 2) (cons true (cons false (rep (k + 3) [true] (blank)))) (cons false (cons false (cons true (cons false (W)))))
  have h2 : steps 6 ⟨rep (M + 2) [true, false] (cons true (cons false (rep (k + 3) [true] (blank)))), cons false (cons false (cons true (cons false (W)))), .F⟩ = some ⟨rep (M) [true, false] (cons true (cons false (rep (k + 3) [true] (blank)))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W)))))))), .D⟩ := rfl
  have c3 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((M) * 2) ⟨rep (M) [true, false] (cons true (cons false (rep (k + 3) [true] (blank)))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W)))))))), .D⟩ = some ⟨cons true (cons false (rep (k + 3) [true] (blank))), cons false (rep (M) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))), .D⟩ :=
    g3 (M) (cons true (cons false (rep (k + 3) [true] (blank)))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))
  have h4 : steps 6 ⟨cons true (cons false (rep (k + 3) [true] (blank))), cons false (rep (M) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))), .D⟩ = some ⟨cons false (rep (k) [true] (blank)), cons true (cons false (cons true (cons false (cons true (rep (M) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 1 + ((M + 2) * 4 + (6 + ((M) * 2 + (6))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-- The right part of a second-phase configuration: `0 0 1 0 W`. -/
def Q (W : Tape) : Tape := cons false (cons false (cons true (cons false W)))

/-- **`i` iterations of the second phase**: `1^(k+3i) 0 E> 1 a^(M+2) Q W` reaches `1^k 0 E> 1 a^(M+2) Q (b^i W)`. -/
theorem uiters (i : Nat) : ∀ (M k : Nat) (W : Tape), ∃ t,
    steps t ⟨cons false (rep (k + 3 * i) [true] blank), cons true (rep (M + 2) [false, true] (Q W)), .E⟩ =
      some ⟨cons false (rep k [true] blank), cons true (rep (M + 2) [false, true] (Q (rep i [true, true, false] W))), .E⟩ := by
  induction i with
  | zero => intro M k W; exact ⟨0, rfl⟩
  | succ i ih =>
    intro M k W
    have h1 := uiter M (k + 3 * i) W
    obtain ⟨t, ht⟩ := ih M k (cons true (cons true (cons false W)))
    have e3 : rep i [true, true, false] (cons true (cons true (cons false W))) = rep (i + 1) [true, true, false] W := by
      rw [← rep_app_comm]; rfl
    have e4 : cons true (cons false (cons true (cons false (cons true (rep M [false, true] (Q (cons true (cons true (cons false W))))))))) =
        cons true (rep (M + 2) [false, true] (Q (cons true (cons true (cons false W))))) := rfl
    refine ⟨(6 * M + 21) + t, ?_⟩
    rw [show k + 3 * (i + 1) = k + 3 * i + 3 by omega]
    have h1' : steps (6 * M + 21) ⟨cons false (rep (k + 3 * i + 3) [true] blank), cons true (rep (M + 2) [false, true] (Q W)), .E⟩ =
        some ⟨cons false (rep (k + 3 * i) [true] blank), cons true (rep (M + 2) [false, true] (Q (cons true (cons true (cons false W))))), .E⟩ := by
      rw [← e4]; exact h1
    have := steps_seq trans h1' ht
    rw [e3] at this
    exact this

theorem s0 (x : Nat) (Z : Tape) :
    steps (10 * x + 194) ⟨blank, cons false (cons false (rep (x + 8) [true, false] (cons false (cons true (cons false (Z)))))), .B⟩ = some ⟨rep (x + 4) [true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (blank)))))))))))))))), cons false (cons false (cons true (cons false (cons true (cons true (cons false (Z))))))), .F⟩ := by
  have h0 : steps 102 ⟨blank, cons false (cons false (rep (x + 8) [true, false] (cons false (cons true (cons false (Z)))))), .B⟩ = some ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))))))), rep (x + 6) [true, false] (cons false (cons true (cons false (Z)))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 4 ⟨app [true] L, app [true, false] R, .D⟩ = some ⟨app [true] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(cons true (L)), rep n [true, false] R, .D⟩ = some ⟨(cons true (rep n [true, false] L)), R, .D⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((x + 6) * 4) ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))))))), rep (x + 6) [true, false] (cons false (cons true (cons false (Z)))), .D⟩ = some ⟨cons true (rep (x + 6) [true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))))))), cons false (cons true (cons false (Z))), .D⟩ :=
    g1 (x + 6) (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))))))) (cons false (cons true (cons false (Z))))
  have h2 : steps 5 ⟨cons true (rep (x + 6) [true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))))))), cons false (cons true (cons false (Z))), .D⟩ = some ⟨rep (x + 4) [true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))))))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (Z)))))))), .D⟩ := rfl
  have c3 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((x + 4) * 2) ⟨rep (x + 4) [true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))))))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (Z)))))))), .D⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))))), cons false (rep (x + 4) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (Z))))))))), .D⟩ :=
    g3 (x + 4) (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (blank))))))))))))))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (Z))))))))
  have h4 : steps 39 ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (blank)))))))))))))), cons false (rep (x + 4) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (Z))))))))), .D⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (blank))))))))))))))), rep (x + 4) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (Z)))))))), .F⟩ := rfl
  have c5 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true] R, .F⟩ = some ⟨app [] (app [true, false] L), R, .F⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [false, true] R, .F⟩ = some ⟨(rep n [true, false] L), R, .F⟩ := fun n => cross_r trans c5 n
  have h5 : steps ((x + 4) * 4) ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (blank))))))))))))))), rep (x + 4) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (Z)))))))), .F⟩ = some ⟨rep (x + 4) [true, false] (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (blank)))))))))))))))), cons false (cons false (cons true (cons false (cons true (cons true (cons false (Z))))))), .F⟩ :=
    g5 (x + 4) (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true (blank)))))))))))))))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (Z))))))))
  exact steps_congr trans (a := 102 + ((x + 6) * 4 + (5 + ((x + 4) * 2 + (39 + ((x + 4) * 4)))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

theorem s2 (K : Nat) (Z : Tape) :
    steps (31) ⟨cons true (cons false (cons true (cons false (cons false (rep (K + 2) [true] (blank)))))), cons false (cons false (cons true (cons false (Z)))), .F⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (K) [true] (blank))))))))), cons false (cons true (cons false (Z))), .F⟩ := by
  have h0 : steps 31 ⟨cons true (cons false (cons true (cons false (cons false (rep (K + 2) [true] (blank)))))), cons false (cons false (cons true (cons false (Z)))), .F⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (K) [true] (blank))))))))), cons false (cons true (cons false (Z))), .F⟩ := rfl
  exact steps_congr trans (a := 31) (by omega) (h0)

theorem link1 (K M z : Nat) (W : Tape) :
    steps (2 * M + 29) ⟨cons true (rep (M + 5) [true, false] (rep (K + 3) [true] (blank))), cons true (cons true (cons false (rep (z + 1) [true, false] (cons false (cons true (cons false (W))))))), .D⟩ = some ⟨cons false (rep (K) [true] (blank)), cons true (cons false (cons true (rep (M + 5) [false, true] (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))), .E⟩ := by
  have h0 : steps 15 ⟨cons true (rep (M + 5) [true, false] (rep (K + 3) [true] (blank))), cons true (cons true (cons false (rep (z + 1) [true, false] (cons false (cons true (cons false (W))))))), .D⟩ = some ⟨rep (M + 5) [true, false] (rep (K + 3) [true] (blank)), cons false (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W)))))))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((M + 5) * 2) ⟨rep (M + 5) [true, false] (rep (K + 3) [true] (blank)), cons false (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W)))))))))), .D⟩ = some ⟨rep (K + 3) [true] (blank), cons false (rep (M + 5) [false, true] (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))), .D⟩ :=
    g1 (M + 5) (rep (K + 3) [true] (blank)) (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))
  have h2 : steps 4 ⟨rep (K + 3) [true] (blank), cons false (rep (M + 5) [false, true] (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))), .D⟩ = some ⟨cons false (rep (K) [true] (blank)), cons true (cons false (cons true (rep (M + 5) [false, true] (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 15 + ((M + 5) * 2 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

theorem link3 (K M z : Nat) (W : Tape) :
    steps (2 * M + 49) ⟨cons true (rep (M + 5) [true, false] (rep (K + 3) [true] (blank))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (rep (z + 1) [true, false] (cons false (cons true (cons false (W))))))))))))), .D⟩ = some ⟨cons false (rep (K) [true] (blank)), cons true (cons false (cons true (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))), .E⟩ := by
  have h0 : steps 35 ⟨cons true (rep (M + 5) [true, false] (rep (K + 3) [true] (blank))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (rep (z + 1) [true, false] (cons false (cons true (cons false (W))))))))))))), .D⟩ = some ⟨rep (M + 5) [true, false] (rep (K + 3) [true] (blank)), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W)))))))))))))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((M + 5) * 2) ⟨rep (M + 5) [true, false] (rep (K + 3) [true] (blank)), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W)))))))))))))))), .D⟩ = some ⟨rep (K + 3) [true] (blank), cons false (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))), .D⟩ :=
    g1 (M + 5) (rep (K + 3) [true] (blank)) (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))
  have h2 : steps 4 ⟨rep (K + 3) [true] (blank), cons false (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))), .D⟩ = some ⟨cons false (rep (K) [true] (blank)), cons true (cons false (cons true (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 35 + ((M + 5) * 2 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

theorem link5 (K M z : Nat) (W : Tape) :
    steps (2 * M + 69) ⟨cons true (rep (M + 5) [true, false] (rep (K + 3) [true] (blank))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (rep (z + 1) [true, false] (cons false (cons true (cons false (W))))))))))))))))))), .D⟩ = some ⟨cons false (rep (K) [true] (blank)), cons true (cons false (cons true (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))), .E⟩ := by
  have h0 : steps 55 ⟨cons true (rep (M + 5) [true, false] (rep (K + 3) [true] (blank))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (rep (z + 1) [true, false] (cons false (cons true (cons false (W))))))))))))))))))), .D⟩ = some ⟨rep (M + 5) [true, false] (rep (K + 3) [true] (blank)), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W)))))))))))))))))))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((M + 5) * 2) ⟨rep (M + 5) [true, false] (rep (K + 3) [true] (blank)), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W)))))))))))))))))))))), .D⟩ = some ⟨rep (K + 3) [true] (blank), cons false (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))), .D⟩ :=
    g1 (M + 5) (rep (K + 3) [true] (blank)) (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))
  have h2 : steps 4 ⟨rep (K + 3) [true] (blank), cons false (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))), .D⟩ = some ⟨cons false (rep (K) [true] (blank)), cons true (cons false (cons true (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 55 + ((M + 5) * 2 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

theorem link7 (K M z : Nat) (W : Tape) :
    steps (2 * M + 89) ⟨cons true (rep (M + 5) [true, false] (rep (K + 3) [true] (blank))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (rep (z + 1) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))), .D⟩ = some ⟨cons false (rep (K) [true] (blank)), cons true (cons false (cons true (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))))))))), .E⟩ := by
  have h0 : steps 75 ⟨cons true (rep (M + 5) [true, false] (rep (K + 3) [true] (blank))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (rep (z + 1) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))), .D⟩ = some ⟨rep (M + 5) [true, false] (rep (K + 3) [true] (blank)), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W)))))))))))))))))))))))))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((M + 5) * 2) ⟨rep (M + 5) [true, false] (rep (K + 3) [true] (blank)), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W)))))))))))))))))))))))))))), .D⟩ = some ⟨rep (K + 3) [true] (blank), cons false (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))))))), .D⟩ :=
    g1 (M + 5) (rep (K + 3) [true] (blank)) (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))))))
  have h2 : steps 4 ⟨rep (K + 3) [true] (blank), cons false (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))))))), .D⟩ = some ⟨cons false (rep (K) [true] (blank)), cons true (cons false (cons true (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 75 + ((M + 5) * 2 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

theorem link9 (K M z : Nat) (W : Tape) :
    steps (2 * M + 109) ⟨cons true (rep (M + 5) [true, false] (rep (K + 3) [true] (blank))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (rep (z + 1) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))))))))), .D⟩ = some ⟨cons false (rep (K) [true] (blank)), cons true (cons false (cons true (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))))))))))))))), .E⟩ := by
  have h0 : steps 95 ⟨cons true (rep (M + 5) [true, false] (rep (K + 3) [true] (blank))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (rep (z + 1) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))))))))), .D⟩ = some ⟨rep (M + 5) [true, false] (rep (K + 3) [true] (blank)), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W)))))))))))))))))))))))))))))))))), .D⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((M + 5) * 2) ⟨rep (M + 5) [true, false] (rep (K + 3) [true] (blank)), cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W)))))))))))))))))))))))))))))))))), .D⟩ = some ⟨rep (K + 3) [true] (blank), cons false (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))))))))))))), .D⟩ :=
    g1 (M + 5) (rep (K + 3) [true] (blank)) (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))))))))))))
  have h2 : steps 4 ⟨rep (K + 3) [true] (blank), cons false (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))))))))))))), .D⟩ = some ⟨cons false (rep (K) [true] (blank)), cons true (cons false (cons true (rep (M + 5) [false, true] (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (rep (z) [true, false] (cons false (cons true (cons false (W))))))))))))))))))))))))))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 95 + ((M + 5) * 2 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))

theorem fin (M : Nat) (W : Tape) :
    steps (6 * M + 21) ⟨cons false (cons true (cons true (blank))), cons true (rep (M + 2) [false, true] (cons false (cons false (cons true (cons false (W)))))), .E⟩ = some ⟨blank, cons false (cons false (cons true (cons false (cons true (cons false (cons true (rep (M) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))))))))), .B⟩ := by
  have h0 : steps 1 ⟨cons false (cons true (cons true (blank))), cons true (rep (M + 2) [false, true] (cons false (cons false (cons true (cons false (W)))))), .E⟩ = some ⟨cons true (cons false (cons true (cons true (blank)))), rep (M + 2) [false, true] (cons false (cons false (cons true (cons false (W))))), .F⟩ := rfl
  have c1 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true] R, .F⟩ = some ⟨app [] (app [true, false] L), R, .F⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [false, true] R, .F⟩ = some ⟨(rep n [true, false] L), R, .F⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((M + 2) * 4) ⟨cons true (cons false (cons true (cons true (blank)))), rep (M + 2) [false, true] (cons false (cons false (cons true (cons false (W))))), .F⟩ = some ⟨rep (M + 2) [true, false] (cons true (cons false (cons true (cons true (blank))))), cons false (cons false (cons true (cons false (W)))), .F⟩ :=
    g1 (M + 2) (cons true (cons false (cons true (cons true (blank))))) (cons false (cons false (cons true (cons false (W)))))
  have h2 : steps 6 ⟨rep (M + 2) [true, false] (cons true (cons false (cons true (cons true (blank))))), cons false (cons false (cons true (cons false (W)))), .F⟩ = some ⟨rep (M) [true, false] (cons true (cons false (cons true (cons true (blank))))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W)))))))), .D⟩ := rfl
  have c3 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .D⟩ = some ⟨L, (cons false (rep n [false, true] R)), .D⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((M) * 2) ⟨rep (M) [true, false] (cons true (cons false (cons true (cons true (blank))))), cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W)))))))), .D⟩ = some ⟨cons true (cons false (cons true (cons true (blank)))), cons false (rep (M) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))), .D⟩ :=
    g3 (M) (cons true (cons false (cons true (cons true (blank))))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))
  have h4 : steps 6 ⟨cons true (cons false (cons true (cons true (blank)))), cons false (rep (M) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))), .D⟩ = some ⟨blank, cons false (cons false (cons true (cons false (cons true (cons false (cons true (rep (M) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (W))))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 1 + ((M + 2) * 4 + (6 + ((M) * 2 + (6))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (h4)))))

/-! ## The whole cycle -/

/-- The main event `0^inf B> 0 0 a^x 0 a b^y a^z 0 a W` (a = `10`, b = `110`). -/
def ev (x y z : Nat) (W : Tape) : Cfg St :=
  ⟨blank, cons false (cons false (rep x [true, false] (cons false (cons true (cons false
    (rep y [true, true, false] (rep z [true, false] (cons false (cons true (cons false W)))))))))), .B⟩

theorem rep10 : ∀ (q : Nat) (s : Tape), rep (10 * q) [true, true, false] s = rep q [true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false] s
  | 0, _ => rfl
  | q + 1, s => by
    rw [show 10 * (q + 1) = 10 + 10 * q by omega, rep_add 10 (10 * q), rep10 q s]; rfl

theorem rep15 : ∀ (q : Nat) (s : Tape), rep q [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false] s = rep (15 * q) [true, false] s
  | 0, _ => rfl
  | q + 1, s => by
    rw [show 15 * (q + 1) = 15 + 15 * q by omega, rep_add 15 (15 * q), ← rep15 q s]; rfl

theorem rot : ∀ (M : Nat) (s : Tape), cons true (rep M [false, true] (cons false s)) = rep (M + 1) [true, false] s
  | 0, _ => rfl
  | M + 1, s => by
    show cons true (cons false (cons true (rep M [false, true] (cons false s)))) = _
    rw [rot M s]; rfl

/-- What a link from the end of the b-walk to the second phase does, for a residue `r` of the b-block. -/
def LinkOK (r e : Nat) : Prop := ∀ (K M z : Nat) (W : Tape), ∃ t,
  steps t ⟨cons true (rep (M + 5) [true, false] (rep (K + 3) [true] blank)),
      rep r [true, true, false] (rep (z + 1) [true, false] (cons false (cons true (cons false W)))), .D⟩ =
    some ⟨cons false (rep K [true] blank),
      cons true (rep (M + 6 + e) [false, true] (Q (cons true (rep z [true, false] (cons false (cons true (cons false W))))))), .E⟩

theorem link_1 : LinkOK 1 0 := fun K M z W => ⟨_, link1 K M z W⟩
theorem link_3 : LinkOK 3 3 := fun K M z W => ⟨_, (link3 K M z W).trans (by
  rw [show M + 6 + 3 = (M + 5 + 1) + 3 by omega, rep_add (M + 5 + 1) 3]; rfl)⟩
theorem link_5 : LinkOK 5 6 := fun K M z W => ⟨_, (link5 K M z W).trans (by
  rw [show M + 6 + 6 = (M + 5 + 1) + 6 by omega, rep_add (M + 5 + 1) 6]; rfl)⟩
theorem link_7 : LinkOK 7 9 := fun K M z W => ⟨_, (link7 K M z W).trans (by
  rw [show M + 6 + 9 = (M + 5 + 1) + 9 by omega, rep_add (M + 5 + 1) 9]; rfl)⟩
theorem link_9 : LinkOK 9 12 := fun K M z W => ⟨_, (link9 K M z W).trans (by
  rw [show M + 6 + 12 = (M + 5 + 1) + 12 by omega, rep_add (M + 5 + 1) 12]; rfl)⟩

/-- **One cycle of the main loop**, for a b-block `3i+y+6 = 10q+r` whose residue has a link. -/
theorem cycle {r e : Nat} (hl : LinkOK r e) (i q y z : Nat) (W : Tape) (hB : 3 * i + y + 6 = 10 * q + r) :
    ∃ t, steps t (ev (6 * i + 10) y (z + 2) W) = some (ev (15 * q + e + 7) (i + 2) z W) := by
  have h0 := s0 (6 * i + 2) (rep y [true, true, false] (rep (z + 2) [true, false] (cons false (cons true (cons false W)))))
  have e0 : rep (6 * i + 2 + 4) [true, false] (cons true (cons false (cons true (cons false (cons true (cons false
      (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons true blank))))))))))))))) =
      rep (1 + 2 * (3 * i + 5) + 1) [true, false] (cons false (rep 2 [true] blank)) := by
    rw [show 1 + 2 * (3 * i + 5) + 1 = (6 * i + 2 + 4) + 6 by omega, rep_add (6 * i + 2 + 4) 6]; rfl
  rw [e0] at h0
  obtain ⟨t1, h1⟩ := trips (3 * i + 5) 1 2 (rep y [true, true, false] (rep (z + 2) [true, false] (cons false (cons true (cons false W)))))
  have h2 := s2 (3 * i + 5) (rep (3 * i + 5 + 1 + y) [true, true, false] (rep (z + 2) [true, false] (cons false (cons true (cons false W)))))
  have e2 : (⟨rep (1 + 1) [true, false] (cons false (rep (2 + (3 * i + 5)) [true] blank)),
      P (rep (3 * i + 5) [true, true, false] (rep y [true, true, false] (rep (z + 2) [true, false] (cons false (cons true (cons false W)))))), .F⟩ : Cfg St) =
      ⟨cons true (cons false (cons true (cons false (cons false (rep (3 * i + 5 + 2) [true] blank))))),
       cons false (cons false (cons true (cons false (rep (3 * i + 5 + 1 + y) [true, true, false] (rep (z + 2) [true, false] (cons false (cons true (cons false W)))))))), .F⟩ := by
    rw [show 2 + (3 * i + 5) = 3 * i + 5 + 2 by omega, show 3 * i + 5 + 1 + y = 1 + (3 * i + 5 + y) by omega,
      rep_add 1 (3 * i + 5 + y), rep_add (3 * i + 5) y]; rfl
  rw [e2] at h1
  have e3 : rep (3 * i + 5 + 1 + y) [true, true, false] (rep (z + 2) [true, false] (cons false (cons true (cons false W)))) =
      rep q [true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false]
        (rep r [true, true, false] (rep (z + 1 + 1) [true, false] (cons false (cons true (cons false W))))) := by
    rw [show 3 * i + 5 + 1 + y = 10 * q + r by omega, rep_add (10 * q) r, rep10]
  rw [e3] at h1 h2
  have h3 := bwalk q (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (3 * i + 5) [true] blank)))))))))
    (rep r [true, true, false] (rep (z + 1 + 1) [true, false] (cons false (cons true (cons false W)))))
  have e4 : cons true (rep q [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]
      (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (3 * i + 5) [true] blank)))))))))))) =
      cons true (rep (15 * q + 5) [true, false] (rep ((3 * i + 2) + 3) [true] blank)) := by
    rw [rep15, rep_add (15 * q) 5]; rfl
  rw [e4] at h3
  obtain ⟨t4, h4⟩ := hl (3 * i + 2) (15 * q) (z + 1) W
  obtain ⟨t5, h5⟩ := uiters i (15 * q + 4 + e) 2 (cons true (rep (z + 1) [true, false] (cons false (cons true (cons false W)))))
  rw [show 2 + 3 * i = 3 * i + 2 by omega, show 15 * q + 4 + e + 2 = 15 * q + 6 + e by omega] at h5
  have h6 := fin (15 * q + 4 + e) (rep i [true, true, false] (cons true (rep (z + 1) [true, false] (cons false (cons true (cons false W))))))
  rw [show 15 * q + 4 + e + 2 = 15 * q + 6 + e by omega] at h6
  have e6 : (⟨blank, cons false (cons false (cons true (cons false (cons true (cons false (cons true
      (rep (15 * q + 4 + e) [false, true] (cons false (cons false (cons true (cons false (cons true (cons true (cons false
      (rep i [true, true, false] (cons true (rep (z + 1) [true, false] (cons false (cons true (cons false W)))))))))))))))))))), .B⟩ : Cfg St) =
      ev (15 * q + e + 7) (i + 2) z W := by
    unfold ev
    rw [rot, show 15 * q + e + 7 = 2 + (15 * q + 4 + e + 1) by omega, rep_add 2 (15 * q + 4 + e + 1),
      show i + 2 = 1 + (i + 1) by omega, rep_add 1 (i + 1), ← rep_app_comm i [true, true, false]]
    rfl
  rw [e6] at h6
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 h6)))))⟩

/-- **The main loop**: `0 0 a^(6i+10) 0 a b^(i+1) a^(z+2) 0 a W` reaches `0 0 a^(6i+16) 0 a b^(i+2) a^z 0 a W`,
for every `i`, `z` and every tape `W` beyond. -/
theorem main_loop (i z : Nat) (W : Tape) : ∃ t, steps t (ev (6 * i + 10) (i + 1) (z + 2) W) = some (ev (6 * (i + 1) + 10) (i + 2) z W) := by
  have hr : (4 * i + 7) % 10 = 1 ∨ (4 * i + 7) % 10 = 3 ∨ (4 * i + 7) % 10 = 5 ∨ (4 * i + 7) % 10 = 7 ∨ (4 * i + 7) % 10 = 9 := by omega
  rcases hr with h | h | h | h | h
  · have := cycle link_1 i ((4 * i + 7) / 10) (i + 1) z W (by omega)
    rwa [show 15 * ((4 * i + 7) / 10) + 0 + 7 = 6 * (i + 1) + 10 by omega] at this
  · have := cycle link_3 i ((4 * i + 7) / 10) (i + 1) z W (by omega)
    rwa [show 15 * ((4 * i + 7) / 10) + 3 + 7 = 6 * (i + 1) + 10 by omega] at this
  · have := cycle link_5 i ((4 * i + 7) / 10) (i + 1) z W (by omega)
    rwa [show 15 * ((4 * i + 7) / 10) + 6 + 7 = 6 * (i + 1) + 10 by omega] at this
  · have := cycle link_7 i ((4 * i + 7) / 10) (i + 1) z W (by omega)
    rwa [show 15 * ((4 * i + 7) / 10) + 9 + 7 = 6 * (i + 1) + 10 by omega] at this
  · have := cycle link_9 i ((4 * i + 7) / 10) (i + 1) z W (by omega)
    rwa [show 15 * ((4 * i + 7) / 10) + 12 + 7 = 6 * (i + 1) + 10 by omega] at this

/-- **`m` turns of the main loop at once.** -/
theorem main_loops (m : Nat) : ∀ (i z : Nat) (W : Tape), ∃ t,
    steps t (ev (6 * i + 10) (i + 1) (z + 2 * m) W) = some (ev (6 * (i + m) + 10) (i + m + 1) z W) := by
  induction m with
  | zero => intro i z W; exact ⟨0, rfl⟩
  | succ m ih =>
    intro i z W
    obtain ⟨t1, h1⟩ := main_loop i (z + 2 * m) W
    obtain ⟨t2, h2⟩ := ih (i + 1) z W
    rw [show z + 2 * m + 2 = z + 2 * (m + 1) by omega] at h1
    rw [show i + 1 + m = i + (m + 1) by omega, show i + 1 + 1 = i + 2 by omega] at h2
    exact ⟨_, steps_seq trans h1 h2⟩

end H68492
