import GroupsRaw

/-!
# Groups, and the one-group rules as functions of (p, q)

The tape of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA is read in *groups* `p.q`: the word `(01)^p (11)^q`, cut so
that every group starts with `01`.  This file restates the symbolic runs of `GroupsRaw.lean` with the words written
as functions of the group (`G`, `CvA`, `CvB`) and the interfaces `U1 = 001` (the carry, state B, on the right of the
head) and `U0 = 010` (the return, state C, on the left).  `Pass.lean` composes them.
-/

namespace H89727

open TM

/-! ## Groups -/

abbrev Grp := Nat × Nat

/-- The group `p.q`, the word `(01)^p (11)^q`, as a left block (nearest cell first). -/
def G (g : Grp) (L : Tape) : Tape := rep g.2 [true, true] (rep g.1 [true, false] L)

/-- A list of groups on the left of the head, the first one next to the head. -/
def GL : List Grp → Tape → Tape
  | [], L => L
  | g :: gs, L => G g (GL gs L)

theorem GL_append (a b : List Grp) (L : Tape) : GL (a ++ b) L = GL a (GL b L) := by
  induction a with
  | nil => rfl
  | cons g a ih => simp only [List.cons_append, GL, ih]

def Z6 : List Bool := [false, true, false, false, true, false]
def U1 : List Bool := [false, false, true]
def U0 : List Bool := [false, true, false]

/-- The converted form of `p.(3k)`, a right block. -/
def CvA (p k : Nat) (R : Tape) : Tape := rep p [false, true] (rep k Z6 R)
/-- The converted form of `p.(3k+2)`. -/
def CvB (p k : Nat) (R : Tape) : Tape := rep p [false, true] (cons false (rep k Z6 (app [false, true, false] R)))

theorem rep_tt3 (i : Nat) (X : Tape) : rep (3 * i) [true, true] X = rep i [true, true, true, true, true, true] X := by
  induction i with
  | zero => rfl
  | succ i ih => rw [show 3 * (i + 1) = 3 + 3 * i by omega, rep_add, ih]; rfl

theorem rot_tf (p : Nat) (X : Tape) : rep p [true, false] (cons true X) = cons true (rep p [false, true] X) :=
  (rep_rotate p [true] [false, true] [true, false] rfl X).symm

theorem rot_tt (p : Nat) (X : Tape) : rep p [true, true] (cons true X) = cons true (rep p [true, true] X) :=
  (rep_rotate p [true] [true, true] [true, true] rfl X).symm

theorem rep_in (n : Nat) (w : List Bool) (X : Tape) : rep (n + 1) w X = rep n w (app w X) :=
  (rep_app_comm n w X).symm

/-! ## The carry: a passing group is crossed to the left -/

theorem carry_A (p i : Nat) (L R : Tape) :
    ∃ n, steps n ⟨G (p + 1, 3 * i + 3) L, app U1 R, .B⟩ = some ⟨L, app U1 (CvA (p + 1) (i + 1) R), .B⟩ := by
  refine ⟨_, steps_bridge trans (carryA_raw i p L R) rfl ?_ ?_⟩
  · simp only [G]; rw [show 3 * i + 3 = 3 + 3 * i by omega, rep_add 3 (3 * i), rep_tt3]; rfl
  · simp only [CvA, U1]; rw [rep_in p, rot_tf]; rfl


theorem carry_B (p i : Nat) (L R : Tape) :
    ∃ n, steps n ⟨G (p + 1, 3 * i + 5) L, app U1 R, .B⟩ = some ⟨L, app U1 (CvB (p + 1) (i + 1) R), .B⟩ := by
  refine ⟨_, steps_bridge trans (carryB_raw i p L R) rfl ?_ ?_⟩
  · simp only [G]; rw [show 3 * i + 5 = 5 + 3 * i by omega, rep_add 5 (3 * i), rep_tt3]; rfl
  · simp only [CvB, U1]; rw [rep_in p, rot_tf]; rfl

theorem carry_W (p : Nat) (L R : Tape) :
    ∃ n, steps n ⟨G (p + 1, 2) L, app U1 R, .B⟩ = some ⟨L, app U1 (CvB (p + 1) 0 R), .B⟩ := by
  refine ⟨_, steps_bridge trans (carryW_raw p L R) rfl ?_ ?_⟩
  · rfl
  · simp only [CvB, U1]; rw [rep_in p, rot_tf]; rfl

theorem GL_rep21 (i : Nat) (gs : List Grp) (L : Tape) :
    GL (List.replicate i (2, 1) ++ gs) L = rep i [true, true, true, false, true, false] (GL gs L) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [List.replicate_succ, List.cons_append, GL, ih]; rfl

theorem rot2 (i : Nat) (X : Tape) :
    cons true (cons true (rep i [true, false, true, false, true, true] X)) =
      rep i [true, true, true, false, true, false] (cons true (cons true X)) :=
  rep_rotate i [true, true] [true, false, true, false, true, true] [true, true, true, false, true, false] rfl X

theorem rot1 (i : Nat) (X : Tape) :
    cons true (rep i [true, true, false, true, false, true] X) =
      rep i [true, true, true, false, true, false] (cons true X) :=
  rep_rotate i [true] [true, true, false, true, false, true] [true, true, true, false, true, false] rfl X

/-! ## Turns -/

theorem turn_C (p i : Nat) (L R : Tape) :
    ∃ n, steps n ⟨G (p + 2, 3 * i + 4) L, app U1 R, .B⟩ =
      some ⟨app U0 (GL (List.replicate i (2, 1) ++ [(p + 3, 3)]) L), R, .C⟩ := by
  refine ⟨_, steps_bridge trans (turnC_raw i p L R) rfl ?_ ?_⟩
  · simp only [G]; rw [show 3 * i + 4 = 4 + 3 * i by omega, rep_add 4 (3 * i), rep_tt3]; rfl
  · rw [GL_rep21]; simp only [U0]; rw [rot2]; rfl

theorem turn_E (p : Nat) (L R : Tape) :
    ∃ n, steps n ⟨G (p + 2, 1) L, app U1 R, .B⟩ = some ⟨app [true, true, true] (rep (p + 3) [true, false] L), R, .E⟩ :=
  ⟨_, steps_bridge trans (turnE_raw p L R) rfl rfl rfl⟩

theorem bounce (R : Tape) :
    ∃ n, steps n ⟨blank, app U1 R, .B⟩ = some ⟨app [true, true, true] (rep 1 [true, false] blank), R, .E⟩ := by
  refine ⟨_, steps_bridge trans (bounce_raw R) rfl rfl ?_⟩
  show _ = (⟨cons true (cons true (cons true (cons true (cons false blank)))), R, .E⟩ : Config)
  rw [cons_false_blank]

/-! ## The return: a converted group is restored -/

theorem ret_A (p i : Nat) (L R : Tape) :
    ∃ n, steps n ⟨app U0 L, CvA (p + 1) (i + 1) R, .C⟩ =
      some ⟨app U0 (GL (List.replicate i (2, 1) ++ [(2, p + 2)]) L), R, .C⟩ := by
  refine ⟨_, steps_bridge trans (retA_raw i p L R) rfl rfl ?_⟩
  rw [GL_rep21]; simp only [U0]; rw [rot2]; rfl

theorem ret_B (p i : Nat) (L R : Tape) :
    ∃ n, steps n ⟨app U0 L, CvB (p + 1) i R, .C⟩ =
      some ⟨app U0 (GL (List.replicate i (2, 1) ++ [(2, p + 1)]) L), R, .C⟩ := by
  refine ⟨_, steps_bridge trans (retB_raw i p L R) rfl rfl ?_⟩
  rw [GL_rep21]; simp only [U0]; rw [rot2]; rfl

theorem merge_A (p i P : Nat) (L R : Tape) :
    ∃ n, steps n ⟨app [true, true, true] (rep P [true, false] L), CvA (p + 1) (i + 1) R, .E⟩ =
      some ⟨app U0 (GL (List.replicate i (2, 1) ++ [(P, p + 4)]) L), R, .C⟩ := by
  refine ⟨_, steps_bridge trans (mergeA_raw i p _ R) rfl rfl ?_⟩
  rw [GL_rep21]; simp only [U0]; rw [rot1, rot_tt, rot_tt, rot_tt]; rfl

theorem merge_B (p i P : Nat) (L R : Tape) :
    ∃ n, steps n ⟨app [true, true, true] (rep P [true, false] L), CvB (p + 1) i R, .E⟩ =
      some ⟨app U0 (GL (List.replicate i (2, 1) ++ [(P, p + 3)]) L), R, .C⟩ := by
  refine ⟨_, steps_bridge trans (mergeB_raw i p _ R) rfl rfl ?_⟩
  rw [GL_rep21]; simp only [U0]; rw [rot1, rot_tt, rot_tt, rot_tt]; rfl

/-! ## The right end -/

theorem start_1 (L : Tape) :
    ∃ n, 0 < n ∧ steps n ⟨rep 1 [true, false] L, blank, .B⟩ = some ⟨L, app U1 blank, .B⟩ :=
  ⟨2, by omega, start1_raw L⟩

theorem start_P (p : Nat) (L : Tape) :
    ∃ n, 0 < n ∧ steps n ⟨rep (p + 2) [true, false] L, blank, .B⟩ = some ⟨L, app U1 (rep (p + 1) [false, true] blank), .B⟩ := by
  refine ⟨2 * p + 4, by omega, steps_bridge trans (startP_raw p L) rfl rfl ?_⟩
  simp only [U1]; rw [rot_tf]; rfl

theorem fin_1 (L : Tape) :
    ∃ n, steps n ⟨app U0 L, blank, .C⟩ = some ⟨rep 3 [true, false] L, blank, .B⟩ :=
  ⟨_, steps_bridge trans (fin1_raw L) rfl rfl rfl⟩

theorem fin_P (p : Nat) (L : Tape) :
    ∃ n, steps n ⟨app U0 L, rep (p + 1) [false, true] blank, .C⟩ = some ⟨rep 1 [true, false] (G (2, p + 1) L), blank, .B⟩ :=
  ⟨_, steps_bridge trans (finP_raw p L) rfl rfl rfl⟩

theorem mergeEnd_1 (P : Nat) (L : Tape) :
    ∃ n, steps n ⟨app [true, true, true] (rep P [true, false] L), blank, .E⟩ = some ⟨rep 1 [true, false] (G (P, 2) L), blank, .B⟩ :=
  ⟨_, steps_bridge trans (mergeEnd1_raw _) rfl rfl rfl⟩

theorem mergeEnd_P (p P : Nat) (L : Tape) :
    ∃ n, steps n ⟨app [true, true, true] (rep P [true, false] L), rep (p + 1) [false, true] blank, .E⟩ =
      some ⟨rep 1 [true, false] (G (P, p + 3) L), blank, .B⟩ := by
  refine ⟨_, steps_bridge trans (mergeEndP_raw p _) rfl rfl ?_⟩
  simp only [G]; rw [rot_tt, rot_tt, rot_tt]; rfl

end H89727
