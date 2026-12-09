import Macro

/-!
# The macro rules on canonical configurations, and their iterations

A canonical configuration is the head in A on the left end of the tape, `0^∞ A> P X` with the fixed prefix
`P = 0 1 0 0 w 11110 x` (`w = 1111110`, `x = 111110`) and the level list `X`.  `Macro.lean` proves the drain and
build rounds as the symbolic run writes them; here they are restated on `canon X` (re-bracketing the words with
`rep_rotate`) and iterated by induction:

* `drain_iter`: `w^(a+2+n) 0 0 1^b 0 R` reaches `w^(a+2) 0 0 1^(b+15n) 0 R`  (n drain rounds);
* `build_iter`: `w^(k+1) 11110 w^(c+3n) 0 0 1^d 0 R` reaches `w^(k+1+2n) 11110 w^c 0 0 1^(d+15n) 0 R`;
* `build2_iter`: the same with the separator `11110 11110`.
-/

namespace H39050

open TM

/-- The word w = 1111110. -/
def W : List Bool := [true, true, true, true, true, true, false]
/-- Its rotation 0111111. -/
def W' : List Bool := [false, true, true, true, true, true, true]
/-- The prefix 0 1 0 0 w 11110 x at the left end. -/
def P : List Bool := [false, true, false, false, true, true, true, true, true, true, false,
  true, true, true, true, false, true, true, true, true, true, false]
/-- The separator 11110. -/
def S4 : List Bool := [true, true, true, true, false]

/-- The canonical configuration with level list `X`. -/
def canon (X : Tape) : Config := ⟨blank, app P X, .A⟩

/-- A level `0 0 1^b 0 R` after a block. -/
def run (b : Nat) (R : Tape) : Tape := cons false (cons false (rep b [true] (cons false R)))

theorem ones15 (b : Nat) (R : Tape) :
    app [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
      (rep b [true] R) = rep (b + 15) [true] R := by
  rw [Nat.add_comm, rep_add]; rfl

theorem rotW (n : Nat) (s : Tape) :
    app [true, true, true, true, true, true] (rep n W' (cons false s)) = rep (n + 1) W s := by
  rw [rep_rotate n [true, true, true, true, true, true] W' W rfl]
  exact rep_app_comm n W s

theorem rotW0 (n : Nat) (s : Tape) : rep n W' (cons false s) = cons false (rep n W s) :=
  (rep_rotate n [false] W W' rfl s).symm

theorem drain_c (a b : Nat) (R : Tape) :
    steps (144 * a + 742) (canon (rep (a + 3) W (run b R))) = some (canon (rep (a + 2) W (run (b + 15) R))) := by
  have e : rep (a + 2) W (run (b + 15) R) = app W (app [true, true, true, true, true, true]
      (rep a W' (cons false (cons false (cons false (app [true, true, true, true, true, true, true, true, true,
        true, true, true, true, true, true] (rep b [true] (cons false R)))))))) := by
    rw [rotW, ones15]; rfl
  unfold canon; rw [e]; exact drain a b R

theorem build_c (k c d : Nat) (R : Tape) :
    steps (144 * c + 144 * k + 1042) (canon (rep (k + 1) W (app S4 (rep (c + 3) W (run d R))))) =
      some (canon (rep (k + 3) W (app S4 (rep c W (run (d + 15) R))))) := by
  have e : rep (k + 3) W (app S4 (rep c W (run (d + 15) R))) = app W (app [true, true, true, true, true, true]
      (rep (k + 1) W' (cons false (app [true, true, true, true] (rep c W' (cons false (cons false (cons false
        (app [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
          (rep d [true] (cons false R))))))))))) := by
    rw [rotW0 c, ones15, rotW]; rfl
  unfold canon; rw [e]; exact build c d k R

theorem build2_c (k c d : Nat) (R : Tape) :
    steps (144 * c + 144 * k + 1198) (canon (rep (k + 1) W (app S4 (app S4 (rep (c + 3) W (run d R)))))) =
      some (canon (rep (k + 3) W (app S4 (app S4 (rep c W (run (d + 15) R)))))) := by
  have e : rep (k + 3) W (app S4 (app S4 (rep c W (run (d + 15) R)))) = app W
      (app [true, true, true, true, true, true] (rep (k + 1) W' (cons false (app [true, true, true, true, false,
        true, true, true, true] (rep c W' (cons false (cons false (cons false
        (app [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
          (rep d [true] (cons false R))))))))))) := by
    rw [rotW0 c, ones15, rotW]; rfl
  unfold canon; rw [e]; exact build2 c d k R

/-- n drain rounds. -/
theorem drain_iter (n a b : Nat) (R : Tape) :
    ∃ t, steps t (canon (rep (a + 2 + n) W (run b R))) = some (canon (rep (a + 2) W (run (b + 15 * n) R))) := by
  induction n generalizing b with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (b + 15)
    have h1 := drain_c (a + n) b R
    refine ⟨144 * (a + n) + 742 + t, ?_⟩
    have e1 : a + 2 + (n + 1) = a + n + 3 := by omega
    have e2 : a + n + 2 = a + 2 + n := by omega
    have e3 : b + 15 + 15 * n = b + 15 * (n + 1) := by omega
    rw [e1]; rw [e2] at h1; rw [e3] at ht
    exact steps_seq trans h1 ht

/-- n build rounds. -/
theorem build_iter (n k c d : Nat) (R : Tape) :
    ∃ t, steps t (canon (rep (k + 1) W (app S4 (rep (c + 3 * n) W (run d R))))) =
      some (canon (rep (k + 1 + 2 * n) W (app S4 (rep c W (run (d + 15 * n) R))))) := by
  induction n generalizing k d with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (k + 2) (d + 15)
    have h1 := build_c k (c + 3 * n) d R
    refine ⟨144 * (c + 3 * n) + 144 * k + 1042 + t, ?_⟩
    have e1 : c + 3 * (n + 1) = c + 3 * n + 3 := by omega
    have e2 : k + 3 = k + 2 + 1 := by omega
    have e3 : k + 2 + 1 + 2 * n = k + 1 + 2 * (n + 1) := by omega
    have e4 : d + 15 + 15 * n = d + 15 * (n + 1) := by omega
    rw [e1]; rw [e2] at h1; rw [e3, e4] at ht
    exact steps_seq trans h1 ht

/-- n build rounds with the separator 11110 11110. -/
theorem build2_iter (n k c d : Nat) (R : Tape) :
    ∃ t, steps t (canon (rep (k + 1) W (app S4 (app S4 (rep (c + 3 * n) W (run d R)))))) =
      some (canon (rep (k + 1 + 2 * n) W (app S4 (app S4 (rep c W (run (d + 15 * n) R)))))) := by
  induction n generalizing k d with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (k + 2) (d + 15)
    have h1 := build2_c k (c + 3 * n) d R
    refine ⟨144 * (c + 3 * n) + 144 * k + 1198 + t, ?_⟩
    have e1 : c + 3 * (n + 1) = c + 3 * n + 3 := by omega
    have e2 : k + 3 = k + 2 + 1 := by omega
    have e3 : k + 2 + 1 + 2 * n = k + 1 + 2 * (n + 1) := by omega
    have e4 : d + 15 + 15 * n = d + 15 * (n + 1) := by omega
    rw [e1]; rw [e2] at h1; rw [e3, e4] at ht
    exact steps_seq trans h1 ht

end H39050
