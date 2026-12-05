import Machine

/-! The rules of the left turns of 1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC, written by `py/meet.py lean` from `py/meet_table.json`. Each one takes the configuration right after a left turn (E0 -> 1LA), described by the runs nearest the head, to the configuration right after the next left turn, for every value of the variables and every tape `L`, `R` beyond the runs shown. -/

namespace H154944

open TM

theorem meet_000_p0 : steps 16 ⟨blank, cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (blank))))))))))), .A⟩ := rfl

/-- Rule 0 (first used at step 5): `0^inf  A>  0 1 0 1^2 0^inf` reaches `0^inf  A>  0 1 0^3 1^2 0^2 1^2 0^inf`, the next left turn. -/
theorem meet_000 :
    steps (16) ⟨blank, cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (blank))))))))))), .A⟩ := by
  have hn : 16 = 16 := by omega
  exact steps_congr trans hn ((meet_000_p0))

theorem meet_001_p0 : ∀ R : Tape, steps 9 ⟨blank, cons false (cons true (cons false (cons false (R)))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := fun _ => rfl

/-- Rule 1 (first used at step 21): `0^inf  A>  0 1 0^3 R` reaches `0^inf  A>  0 (10)^2 1^2 0 R`, the next left turn. -/
theorem meet_001 (R : Tape) :
    steps (9) ⟨blank, cons false (cons true (cons false (cons false (cons false (R))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (R)))))))), .A⟩ := by
  have hn : 9 = 9 := by omega
  exact steps_congr trans hn ((meet_001_p0 _))

theorem meet_002_p0 : ∀ R : Tape, steps 25 ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R))))))))))))))), .A⟩ := fun _ => rfl

/-- Rule 2 (first used at step 30): `0^inf  A>  0 (10)^2 1^2 0 1^2 0^2 R` reaches `0^inf  A>  0 (10)^4 0 1 0^2 1^2 R`, the next left turn. -/
theorem meet_002 (R : Tape) :
    steps (25) ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R))))))))))))))), .A⟩ := by
  have hn : 25 = 25 := by omega
  exact steps_congr trans hn ((meet_002_p0 _))

theorem meet_003_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 4) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 4) [true, false] (R)) = rep (v0 + 4) [false, true] (cons false (R)) from
    rep_rotate (v0 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_003_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_003_p2 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_003_p3 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_003_p4 : ∀ R : Tape, steps 3 ⟨blank, cons true (R), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ => rfl

/-- Rule 3 (first used at step 55): `0^inf  A>  0 (10)^(v0+4) 0 R` reaches `0^inf  A>  0 1 0 1 (01)^(v0+4) 1 R`, the next left turn. -/
theorem meet_003 (v0 : Nat) (R : Tape) :
    steps (4 * v0 + 21) ⟨blank, cons false (rep (v0 + 4) [true, false] (cons false (R))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (rep (v0 + 4) [false, true] (cons true (R)))))), .A⟩ := by
  have hn : 0 + ((v0 + 4) * 2 + (2 + ((v0 + 4) * 2 + (3)))) = 4 * v0 + 21 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_003_p0 _ _ _) (steps_seq trans (cross_r trans meet_003_p1 (v0 + 4) _ _) (steps_seq trans (meet_003_p2 _ _) (steps_seq trans (cross_l trans meet_003_p3 (v0 + 4) _ _) (meet_003_p4 _))))))

theorem meet_004_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 4) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 4) [true, false] (R)) = rep (v0 + 4) [false, true] (cons false (R)) from
    rep_rotate (v0 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_004_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_004_p2 : ∀ L R : Tape, steps 9 ⟨L, cons false (cons true (cons true (cons true (cons false (cons false (R)))))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 4 (first used at step 76): `0^inf  A>  0 (10)^(v0+4) 1^3 0^2 R` reaches `0^inf (11)^(v0+4) 1  A>  1^2 0 1^2 R`, the next left turn. -/
theorem meet_004 (v0 : Nat) (R : Tape) :
    steps (2 * v0 + 17) ⟨blank, cons false (rep (v0 + 4) [true, false] (cons true (cons true (cons true (cons false (cons false (R))))))), .A⟩ = some ⟨cons true (rep (v0 + 4) [true, true] (blank)), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 0 + ((v0 + 4) * 2 + (9)) = 2 * v0 + 17 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_004_p0 _ _ _) (steps_seq trans (cross_r trans meet_004_p1 (v0 + 4) _ _) (meet_004_p2 _ _))))

theorem meet_005_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨L, cons true (cons true (cons false (rep (v1 + 2) [true, true] (R)))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (L)))), cons true (rep (v1 + 1) [true, true] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_005_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons true (rep (v1 + 1) [true, true] (R)), .A⟩ = some ⟨L, rep (v1 + 1) [true, true] (cons true (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 1) [true, true] (R)) = rep (v1 + 1) [true, true] (cons true (R)) from
    rep_rotate (v1 + 1) [true] [true, true] [true, true] rfl (R)]
theorem meet_005_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_005_p3 : ∀ v1 : Nat, ∀ L : Tape, steps 6 ⟨rep (v1 + 1) [false, false] (L), cons true (blank), .A⟩ = some ⟨rep (v1) [false, false] (L), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ := fun _ _ => rfl

/-- Rule 5 (first used at step 95): `0^inf (11)^(v0+2) 1  A>  1^2 0 (11)^(v1+2) 0^inf` reaches `0^inf (11)^(v0+2) 1 0^2 1^2 (00)^(v1)  A>  0 1 0 1^2 0^inf`, the next left turn. -/
theorem meet_005 (v0 v1 : Nat) :
    steps (2 * v1 + 12) ⟨cons true (rep (v0 + 2) [true, true] (blank)), cons true (cons true (cons false (rep (v1 + 2) [true, true] (blank)))), .A⟩ = some ⟨rep (v1) [false, false] (cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (blank))))))), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ := by
  have hn : 4 + (0 + ((v1 + 1) * 2 + (6))) = 2 * v1 + 12 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_005_p0 _ _ _) (steps_seq trans (meet_005_p1 _ _ _) (steps_seq trans (cross_r trans meet_005_p2 (v1 + 1) _ _) (meet_005_p3 _ _)))))

theorem meet_006_p0 : ∀ v0 : Nat, ∀ L : Tape, steps 21 ⟨cons false (cons false (cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L)))))))), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ = some ⟨rep (v0 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (blank)))))))))))))))), .C⟩ := fun _ _ => rfl
theorem meet_006_p1 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_006_p2 : ∀ R : Tape, steps 3 ⟨blank, cons true (R), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ => rfl

/-- Rule 6 (first used at step 109): `0^inf (11)^(v0+2) 1 0^2 1^2 0^2  A>  0 1 0 1^2 0^inf` reaches `0^inf  A>  0 1 0 1 (01)^(v0+1) 1 0^3 1 0^4 1^2 0^2 1^2 0^inf`, the next left turn. -/
theorem meet_006 (v0 : Nat) :
    steps (2 * v0 + 26) ⟨cons false (cons false (cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (blank)))))))), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (rep (v0 + 1) [false, true] (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (blank)))))))))))))))))))), .A⟩ := by
  have hn : 21 + ((v0 + 1) * 2 + (3)) = 2 * v0 + 26 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_006_p0 _ _) (steps_seq trans (cross_l trans meet_006_p1 (v0 + 1) _ _) (meet_006_p2 _))))

theorem meet_007_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 4) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 4) [true, false] (R)) = rep (v0 + 4) [false, true] (cons false (R)) from
    rep_rotate (v0 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_007_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_007_p2 : ∀ v0 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v0 + 4) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v0 + 3) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_007_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v0 + 3) [true, true] (L)), R, .C⟩ = some ⟨rep (v0 + 3) [true, true] (cons true (L)), R, .C⟩ := fun v0 L R => by
  simp only [steps_zero, show cons true (rep (v0 + 3) [true, true] (L)) = rep (v0 + 3) [true, true] (cons true (L)) from
    rep_rotate (v0 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_007_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_007_p5 : ∀ R : Tape, steps 5 ⟨cons true (blank), cons true (R), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .A⟩ := fun _ => rfl

/-- Rule 7 (first used at step 141): `0^inf  A>  0 (10)^(v0+4) 1^2 0^3 R` reaches `0^inf  A>  0 1 0^3 1 (01)^(v0+3) 1 0^2 1^2 0 R`, the next left turn. -/
theorem meet_007 (v0 : Nat) (R : Tape) :
    steps (4 * v0 + 28) ⟨blank, cons false (rep (v0 + 4) [true, false] (cons true (cons true (cons false (cons false (cons false (R))))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons false (cons false (cons true (rep (v0 + 3) [false, true] (cons true (cons false (cons false (cons true (cons true (cons false (R))))))))))))), .A⟩ := by
  have hn : 0 + ((v0 + 4) * 2 + (9 + (0 + ((v0 + 3) * 2 + (5))))) = 4 * v0 + 28 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_007_p0 _ _ _) (steps_seq trans (cross_r trans meet_007_p1 (v0 + 4) _ _) (steps_seq trans (meet_007_p2 _ _ _) (steps_seq trans (meet_007_p3 _ _ _) (steps_seq trans (cross_l trans meet_007_p4 (v0 + 3) _ _) (meet_007_p5 _)))))))

theorem meet_008_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 7 ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (rep (v0 + 4) [true, false] (R))))))), .A⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (L))))))), cons false (rep (v0 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_008_p1 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 3) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 3) [true, false] (R)) = rep (v0 + 3) [false, true] (cons false (R)) from
    rep_rotate (v0 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_008_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_008_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v0 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_008_p4 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v0 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v0 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v0 L R => by
  simp only [steps_zero, show cons true (rep (v0 + 2) [true, true] (L)) = rep (v0 + 2) [true, true] (cons true (L)) from
    rep_rotate (v0 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_008_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_008_p6 : ∀ R : Tape, steps 11 ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (blank)))))))), cons true (R), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (R)))))))))))), .A⟩ := fun _ => rfl

/-- Rule 8 (first used at step 182): `0^inf  A>  0 (10)^2 1 (10)^(v0+4) 1^2 0^2 R` reaches `0^inf  A>  0 (10)^4 0^2 1 (01)^(v0+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_008 (v0 : Nat) (R : Tape) :
    steps (4 * v0 + 37) ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (v0 + 4) [true, false] (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (rep (v0 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))), .A⟩ := by
  have hn : 7 + (0 + ((v0 + 3) * 2 + (9 + (0 + ((v0 + 2) * 2 + (11)))))) = 4 * v0 + 37 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_008_p0 _ _ _) (steps_seq trans (meet_008_p1 _ _ _) (steps_seq trans (cross_r trans meet_008_p2 (v0 + 3) _ _) (steps_seq trans (meet_008_p3 _ _ _) (steps_seq trans (meet_008_p4 _ _ _) (steps_seq trans (cross_l trans meet_008_p5 (v0 + 2) _ _) (meet_008_p6 _))))))))

theorem meet_009_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 4) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 4) [true, false] (R)) = rep (v0 + 4) [false, true] (cons false (R)) from
    rep_rotate (v0 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_009_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_009_p2 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_009_p3 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_009_p4 : ∀ R : Tape, steps 3 ⟨blank, cons true (R), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ => rfl

/-- Rule 9 (first used at step 493): `0^inf  A>  0 (10)^(v0+4) 0^2 R` reaches `0^inf  A>  0 1 0 1 (01)^(v0+4) 1 0 R`, the next left turn. -/
theorem meet_009 (v0 : Nat) (R : Tape) :
    steps (4 * v0 + 21) ⟨blank, cons false (rep (v0 + 4) [true, false] (cons false (cons false (R)))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (rep (v0 + 4) [false, true] (cons true (cons false (R))))))), .A⟩ := by
  have hn : 0 + ((v0 + 4) * 2 + (2 + ((v0 + 4) * 2 + (3)))) = 4 * v0 + 21 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_009_p0 _ _ _) (steps_seq trans (cross_r trans meet_009_p1 (v0 + 4) _ _) (steps_seq trans (meet_009_p2 _ _) (steps_seq trans (cross_l trans meet_009_p3 (v0 + 4) _ _) (meet_009_p4 _))))))

theorem meet_010_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 4) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 4) [true, false] (R)) = rep (v0 + 4) [false, true] (cons false (R)) from
    rep_rotate (v0 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_010_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_010_p2 : ∀ L R : Tape, steps 13 ⟨L, cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons false (cons false (cons true (cons true (R))))))), .D⟩ := fun _ _ => rfl
theorem meet_010_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v0 + 4) [true, true] (L)), R, .D⟩ = some ⟨rep (v0 + 4) [true, true] (cons true (L)), R, .D⟩ := fun v0 L R => by
  simp only [steps_zero, show cons true (rep (v0 + 4) [true, true] (L)) = rep (v0 + 4) [true, true] (cons true (L)) from
    rep_rotate (v0 + 4) [true] [true, true] [true, true] rfl (L)]
theorem meet_010_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_010_p5 : ∀ R : Tape, steps 4 ⟨cons true (blank), cons true (R), .D⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ => rfl

/-- Rule 10 (first used at step 550): `0^inf  A>  0 (10)^(v0+4) 1^2 0 1^2 0^2 R` reaches `0^inf  A>  0 (10)^2 (10)^(v0+4) 0 1 0^2 1^2 R`, the next left turn. -/
theorem meet_010 (v0 : Nat) (R : Tape) :
    steps (4 * v0 + 33) ⟨blank, cons false (rep (v0 + 4) [true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (rep (v0 + 4) [true, false] (cons false (cons true (cons false (cons false (cons true (cons true (R)))))))))))), .A⟩ := by
  have hn : 0 + ((v0 + 4) * 2 + (13 + (0 + ((v0 + 4) * 2 + (4))))) = 4 * v0 + 33 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_010_p0 _ _ _) (steps_seq trans (cross_r trans meet_010_p1 (v0 + 4) _ _) (steps_seq trans (meet_010_p2 _ _) (steps_seq trans (meet_010_p3 _ _ _) (steps_seq trans (cross_l trans meet_010_p4 (v0 + 4) _ _) (meet_010_p5 _)))))))

theorem meet_011_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨L, cons true (cons true (cons false (cons true (rep (v1 + 2) [true, true] (R))))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (L)))), rep (v1 + 2) [true, true] (R), .A⟩ := fun _ _ _ => rfl
theorem meet_011_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_011_p2 : ∀ v1 : Nat, ∀ L R : Tape, steps 10 ⟨rep (v1 + 2) [false, false] (L), cons true (cons false (cons true (cons false (cons false (R))))), .A⟩ = some ⟨rep (v1 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 11 (first used at step 735): `0^inf (11)^(v0+2) 1  A>  1^2 0 1 (11)^(v1+2) (10)^2 0^3 R` reaches `0^inf (11)^(v0+2) 1 0^2 1^2 (00)^(v1+1)  A>  0 (10)^2 1^2 0^2 R`, the next left turn. -/
theorem meet_011 (v0 v1 : Nat) (R : Tape) :
    steps (2 * v1 + 18) ⟨cons true (rep (v0 + 2) [true, true] (blank)), cons true (cons true (cons false (cons true (rep (v1 + 2) [true, true] (cons true (cons false (cons true (cons false (cons false (cons false (cons false (R)))))))))))), .A⟩ = some ⟨rep (v1 + 1) [false, false] (cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (blank))))))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .A⟩ := by
  have hn : 4 + ((v1 + 2) * 2 + (10)) = 2 * v1 + 18 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_011_p0 _ _ _) (steps_seq trans (cross_r trans meet_011_p1 (v1 + 2) _ _) (meet_011_p2 _ _ _))))

theorem meet_012_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 20 ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 12 (first used at step 761): `L (00)^(v0+2)  A>  0 (10)^2 1^2 0^2 R` reaches `L (00)^(v0)  A>  0 1 0^3 1 0 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_012 (v0 : Nat) (L R : Tape) :
    steps (20) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))), .A⟩ := by
  have hn : 20 = 20 := by omega
  exact steps_congr trans hn ((meet_012_p0 _ _ _))

theorem meet_013_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons false (R)))), .A⟩ = some ⟨cons false (rep (v0) [false, false] (L)), cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 13 (first used at step 781): `L (00)^(v0+2)  A>  0 1 0^3 R` reaches `L (00)^(v0) 0  A>  0 (10)^2 1^2 0 R`, the next left turn. -/
theorem meet_013 (v0 : Nat) (L R : Tape) :
    steps (9) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons false (cons false (R))))), .A⟩ = some ⟨cons false (rep (v0) [false, false] (L)), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (R)))))))), .A⟩ := by
  have hn : 9 = 9 := by omega
  exact steps_congr trans hn ((meet_013_p0 _ _ _))

theorem meet_014_p0 : ∀ L R : Tape, steps 29 ⟨cons false (cons false (cons false (L))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))))), .A⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))), .A⟩ := fun _ _ => rfl

/-- Rule 14 (first used at step 790): `L 0^3  A>  0 (10)^2 1 (10)^2 1^2 0^2 R` reaches `L  A>  0 (10)^4 0^2 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_014 (L R : Tape) :
    steps (29) ⟨cons false (cons false (cons false (L))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))))), .A⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))), .A⟩ := by
  have hn : 29 = 29 := by omega
  exact steps_congr trans hn ((meet_014_p0 _ _))

theorem meet_015_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 4) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 4) [true, false] (R)) = rep (v1 + 4) [false, true] (cons false (R)) from
    rep_rotate (v1 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_015_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_015_p2 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_015_p3 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_015_p4 : ∀ L R : Tape, steps 5 ⟨cons true (cons true (cons false (cons false (cons true (L))))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (cons true (R)))))), .A⟩ := fun _ _ => rfl

/-- Rule 15 (first used at step 819): `0^inf (11)^(v0+2) 1 0^2 1^2  A>  0 (10)^(v1+4) 0^2 R` reaches `0^inf (11)^(v0+2)  A>  1 (10)^2 1 (01)^(v1+4) 1 0 R`, the next left turn. -/
theorem meet_015 (v0 v1 : Nat) (R : Tape) :
    steps (4 * v1 + 23) ⟨cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (blank)))))), cons false (rep (v1 + 4) [true, false] (cons false (cons false (R)))), .A⟩ = some ⟨rep (v0 + 2) [true, true] (blank), cons true (cons true (cons false (cons true (cons false (cons true (rep (v1 + 4) [false, true] (cons true (cons false (R))))))))), .A⟩ := by
  have hn : 0 + ((v1 + 4) * 2 + (2 + ((v1 + 4) * 2 + (5)))) = 4 * v1 + 23 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_015_p0 _ _ _) (steps_seq trans (cross_r trans meet_015_p1 (v1 + 4) _ _) (steps_seq trans (meet_015_p2 _ _) (steps_seq trans (cross_l trans meet_015_p3 (v1 + 4) _ _) (meet_015_p4 _ _))))))

theorem meet_016_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_016_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_016_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_016_p3 : ∀ L R : Tape, steps 13 ⟨L, cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons false (cons false (cons true (cons true (R))))))), .D⟩ := fun _ _ => rfl
theorem meet_016_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 3) [true, true] (L)), R, .D⟩ = some ⟨rep (v1 + 3) [true, true] (cons true (L)), R, .D⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 3) [true, true] (L)) = rep (v1 + 3) [true, true] (cons true (L)) from
    rep_rotate (v1 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_016_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_016_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (rep (v0 + 2) [true, true] (L)))), cons true (R), .D⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 16 (first used at step 842): `0^inf (11)^(v0+2)  A>  1 (10)^(v1+4) 1^2 0 1^2 0^2 R` reaches `0^inf (11)^(v0+1) 1  A>  1 (10)^2 (10)^(v1+3) 0 1 0^2 1^2 R`, the next left turn. -/
theorem meet_016 (v0 v1 : Nat) (R : Tape) :
    steps (4 * v1 + 31) ⟨rep (v0 + 2) [true, true] (blank), cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (blank)), cons true (cons true (cons false (cons true (cons false (rep (v1 + 3) [true, false] (cons false (cons true (cons false (cons false (cons true (cons true (R)))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (13 + (0 + ((v1 + 3) * 2 + (4)))))) = 4 * v1 + 31 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_016_p0 _ _ _) (steps_seq trans (meet_016_p1 _ _ _) (steps_seq trans (cross_r trans meet_016_p2 (v1 + 3) _ _) (steps_seq trans (meet_016_p3 _ _) (steps_seq trans (meet_016_p4 _ _ _) (steps_seq trans (cross_l trans meet_016_p5 (v1 + 3) _ _) (meet_016_p6 _ _ _))))))))

theorem meet_017_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_017_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_017_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_017_p3 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_017_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_017_p5 : ∀ L R : Tape, steps 3 ⟨cons false (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ => rfl

/-- Rule 17 (first used at step 881): `0^inf (11)^(v0+2) 1  A>  1 (10)^(v1+4) 0 R` reaches `0^inf (11)^(v0+2)  A>  1^2 0 1 (01)^(v1+3) 1 R`, the next left turn. -/
theorem meet_017 (v0 v1 : Nat) (R : Tape) :
    steps (4 * v1 + 19) ⟨cons true (rep (v0 + 2) [true, true] (blank)), cons true (rep (v1 + 4) [true, false] (cons false (R))), .A⟩ = some ⟨rep (v0 + 2) [true, true] (blank), cons true (cons true (cons false (cons true (rep (v1 + 3) [false, true] (cons true (R)))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (2 + ((v1 + 3) * 2 + (3))))) = 4 * v1 + 19 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_017_p0 _ _ _) (steps_seq trans (meet_017_p1 _ _ _) (steps_seq trans (cross_r trans meet_017_p2 (v1 + 3) _ _) (steps_seq trans (meet_017_p3 _ _) (steps_seq trans (cross_l trans meet_017_p4 (v1 + 3) _ _) (meet_017_p5 _ _)))))))

theorem meet_018_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_018_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_018_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_018_p3 : ∀ L R : Tape, steps 9 ⟨L, cons false (cons true (cons true (cons true (cons false (cons false (R)))))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 18 (first used at step 912): `0^inf (11)^(v0+2)  A>  1 (10)^(v1+4) 1^3 0^2 R` reaches `0^inf (11)^(v0+2) 0^2 (11)^(v1+3) 1  A>  1^2 0 1^2 R`, the next left turn. -/
theorem meet_018 (v0 v1 : Nat) (R : Tape) :
    steps (2 * v1 + 17) ⟨rep (v0 + 2) [true, true] (blank), cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons true (cons false (cons false (R))))))), .A⟩ = some ⟨cons true (rep (v1 + 3) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (blank))))), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (9))) = 2 * v1 + 17 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_018_p0 _ _ _) (steps_seq trans (meet_018_p1 _ _ _) (steps_seq trans (cross_r trans meet_018_p2 (v1 + 3) _ _) (meet_018_p3 _ _)))))

theorem meet_019_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨L, cons true (cons true (cons false (rep (v1 + 2) [true, true] (R)))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (L)))), cons true (rep (v1 + 1) [true, true] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_019_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons true (rep (v1 + 1) [true, true] (R)), .A⟩ = some ⟨L, rep (v1 + 1) [true, true] (cons true (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 1) [true, true] (R)) = rep (v1 + 1) [true, true] (cons true (R)) from
    rep_rotate (v1 + 1) [true] [true, true] [true, true] rfl (R)]
theorem meet_019_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_019_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨rep (v1 + 1) [false, false] (L), cons true (cons false (cons false (R))), .A⟩ = some ⟨rep (v1) [false, false] (L), cons false (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 19 (first used at step 935): `L (11)^(v0+2) 1  A>  1^2 0 (11)^(v1+2) 0^2 R` reaches `L (11)^(v0+2) 1 0^2 1^2 (00)^(v1)  A>  0 1 0 1^2 R`, the next left turn. -/
theorem meet_019 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 12) ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (cons true (cons false (rep (v1 + 2) [true, true] (cons false (cons false (R)))))), .A⟩ = some ⟨rep (v1) [false, false] (cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L))))))), cons false (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 4 + (0 + ((v1 + 1) * 2 + (6))) = 2 * v1 + 12 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_019_p0 _ _ _) (steps_seq trans (meet_019_p1 _ _ _) (steps_seq trans (cross_r trans meet_019_p2 (v1 + 1) _ _) (meet_019_p3 _ _ _)))))

theorem meet_020_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨L, cons false (cons true (cons false (rep (v1 + 2) [true, true] (R)))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (L)))), cons true (rep (v1 + 1) [true, true] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_020_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons true (rep (v1 + 1) [true, true] (R)), .A⟩ = some ⟨L, rep (v1 + 1) [true, true] (cons true (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 1) [true, true] (R)) = rep (v1 + 1) [true, true] (cons true (R)) from
    rep_rotate (v1 + 1) [true] [true, true] [true, true] rfl (R)]
theorem meet_020_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_020_p3 : ∀ v1 : Nat, ∀ L : Tape, steps 6 ⟨rep (v1 + 1) [false, false] (L), cons true (blank), .A⟩ = some ⟨rep (v1) [false, false] (L), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ := fun _ _ => rfl

/-- Rule 20 (first used at step 953): `L (00)^(v0+2)  A>  0 1 0 (11)^(v1+2) 0^inf` reaches `L (00)^(v0+2) 1^4 (00)^(v1)  A>  0 1 0 1^2 0^inf`, the next left turn. -/
theorem meet_020 (v0 v1 : Nat) (L : Tape) :
    steps (2 * v1 + 12) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (rep (v1 + 2) [true, true] (blank)))), .A⟩ = some ⟨rep (v1) [false, false] (cons true (cons true (cons true (cons true (rep (v0 + 2) [false, false] (L)))))), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ := by
  have hn : 4 + (0 + ((v1 + 1) * 2 + (6))) = 2 * v1 + 12 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_020_p0 _ _ _) (steps_seq trans (meet_020_p1 _ _ _) (steps_seq trans (cross_r trans meet_020_p2 (v1 + 1) _ _) (meet_020_p3 _ _)))))

theorem meet_021_p0 : ∀ L : Tape, steps 11 ⟨L, cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons false (cons true (cons true (blank)))))), .C⟩ := fun _ => rfl
theorem meet_021_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_021_p2 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_021_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 5 ⟨cons true (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 21 (first used at step 965): `L (00)^(v0+2) (11)^(v1+2)  A>  0 1 0 1^2 0^inf` reaches `L (00)^(v0)  A>  0 1 0^3 1 (01)^(v1+2) 1 0^2 1^2 0^inf`, the next left turn. -/
theorem meet_021 (v0 v1 : Nat) (L : Tape) :
    steps (2 * v1 + 20) ⟨rep (v1 + 2) [true, true] (rep (v0 + 2) [false, false] (L)), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (rep (v1 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (blank)))))))))))), .A⟩ := by
  have hn : 11 + (0 + ((v1 + 2) * 2 + (5))) = 2 * v1 + 20 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_021_p0 _) (steps_seq trans (meet_021_p1 _ _ _) (steps_seq trans (cross_l trans meet_021_p2 (v1 + 2) _ _) (meet_021_p3 _ _ _)))))

theorem meet_022_p0 : ∀ L R : Tape, steps 9 ⟨cons false (cons false (cons true (L))), cons false (cons true (cons false (cons false (R)))), .A⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := fun _ _ => rfl

/-- Rule 22 (first used at step 985): `L 1^2 0^2  A>  0 1 0^3 R` reaches `L 1  A>  1 (10)^2 1^2 0 R`, the next left turn. -/
theorem meet_022 (L R : Tape) :
    steps (9) ⟨cons false (cons false (cons true (cons true (L)))), cons false (cons true (cons false (cons false (cons false (R))))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (R)))))))), .A⟩ := by
  have hn : 9 = 9 := by omega
  exact steps_congr trans hn ((meet_022_p0 _ _))

theorem meet_023_p0 : ∀ L R : Tape, steps 30 ⟨L, cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))))))), .A⟩ = some ⟨L, cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))), .E⟩ := fun _ _ => rfl
theorem meet_023_p1 : ∀ L R : Tape, steps 1 ⟨cons true (L), cons false (R), .E⟩ = some ⟨L, cons true (cons true (R)), .A⟩ := fun _ _ => rfl

/-- Rule 23 (first used at step 994): `L 1  A>  1 (10)^2 1 (10)^3 1^2 0^2 R` reaches `L  A>  1 (10)^3 0^2 1 0 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_023 (L R : Tape) :
    steps (31) ⟨cons true (L), cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))))))), .A⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))), .A⟩ := by
  have hn : 30 + (1) = 31 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_023_p0 _ _) (meet_023_p1 _ _)))

theorem meet_024_p0 : ∀ L R : Tape, steps 15 ⟨cons false (L), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))))), .A⟩ := fun _ _ => rfl

/-- Rule 24 (first used at step 1025): `L 0^2  A>  1 (10)^3 0^2 R` reaches `L 0  A>  0 (10)^3 1^2 0 R`, the next left turn. -/
theorem meet_024 (L R : Tape) :
    steps (15) ⟨cons false (cons false (L)), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (R))))))))), .A⟩ = some ⟨cons false (L), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (R)))))))))), .A⟩ := by
  have hn : 15 = 15 := by omega
  exact steps_congr trans hn ((meet_024_p0 _ _))

theorem meet_025_p0 : ∀ L R : Tape, steps 30 ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))))))), .A⟩ = some ⟨L, cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))), .C⟩ := fun _ _ => rfl
theorem meet_025_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨cons false (cons true (rep (v1 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons true (R))))), .C⟩ := fun _ _ _ => rfl
theorem meet_025_p2 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_025_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 25 (first used at step 1040): `0^inf (11)^(v0+2) 0^2 (11)^(v1+2) 1 0  A>  0 (10)^3 1 (10)^2 1^2 0^2 R` reaches `0^inf (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+1) 1 0^2 (10)^4 0^2 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_025 (v0 v1 : Nat) (R : Tape) :
    steps (2 * v1 + 39) ⟨cons false (cons true (rep (v1 + 2) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (blank)))))), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (blank)), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))))))), .A⟩ := by
  have hn : 30 + (4 + ((v1 + 1) * 2 + (3))) = 2 * v1 + 39 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_025_p0 _ _) (steps_seq trans (meet_025_p1 _ _ _) (steps_seq trans (cross_l trans meet_025_p2 (v1 + 1) _ _) (meet_025_p3 _ _ _)))))

theorem meet_026_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_026_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_026_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_026_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v1 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_026_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_026_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_026_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_026_p7 : ∀ R : Tape, steps 3 ⟨blank, cons true (R), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ => rfl

/-- Rule 26 (first used at step 1087): `0^inf (11)^(v0+2) 1  A>  1 (10)^(v1+4) 1^2 0^2 R` reaches `0^inf  A>  0 1 0 1 (01)^(v0+1) 1 0^4 1 (01)^(v1+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_026 (v0 v1 : Nat) (R : Tape) :
    steps (2 * v0 + 4 * v1 + 32) ⟨cons true (rep (v0 + 2) [true, true] (blank)), cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (rep (v0 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v1 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (9 + (0 + ((v1 + 2) * 2 + (6 + ((v0 + 1) * 2 + (3)))))))) = 2 * v0 + 4 * v1 + 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_026_p0 _ _ _) (steps_seq trans (meet_026_p1 _ _ _) (steps_seq trans (cross_r trans meet_026_p2 (v1 + 3) _ _) (steps_seq trans (meet_026_p3 _ _ _) (steps_seq trans (meet_026_p4 _ _ _) (steps_seq trans (cross_l trans meet_026_p5 (v1 + 2) _ _) (steps_seq trans (meet_026_p6 _ _ _) (steps_seq trans (cross_l trans meet_026_p5 (v0 + 1) _ _) (meet_026_p7 _))))))))))

theorem meet_027_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 4) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 4) [true, false] (R)) = rep (v0 + 4) [false, true] (cons false (R)) from
    rep_rotate (v0 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_027_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_027_p2 : ∀ v0 v1 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v0 + 4) [true, true] (L), cons false (cons true (cons true (rep (v1 + 2) [false, false] (R)))), .A⟩ = some ⟨cons true (rep (v0 + 3) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (rep (v1 + 1) [false, false] (R))))))), .C⟩ := fun _ _ _ _ => rfl
theorem meet_027_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v0 + 3) [true, true] (L)), R, .C⟩ = some ⟨rep (v0 + 3) [true, true] (cons true (L)), R, .C⟩ := fun v0 L R => by
  simp only [steps_zero, show cons true (rep (v0 + 3) [true, true] (L)) = rep (v0 + 3) [true, true] (cons true (L)) from
    rep_rotate (v0 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_027_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_027_p5 : ∀ R : Tape, steps 5 ⟨cons true (blank), cons true (R), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .A⟩ := fun _ => rfl

/-- Rule 27 (first used at step 1153): `0^inf  A>  0 (10)^(v0+4) 1^2 (00)^(v1+2) R` reaches `0^inf  A>  0 1 0^3 1 (01)^(v0+3) 1 0^2 1^2 (00)^(v1+1) R`, the next left turn. -/
theorem meet_027 (v0 v1 : Nat) (R : Tape) :
    steps (4 * v0 + 28) ⟨blank, cons false (rep (v0 + 4) [true, false] (cons true (cons true (rep (v1 + 2) [false, false] (R))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons false (cons false (cons true (rep (v0 + 3) [false, true] (cons true (cons false (cons false (cons true (cons true (rep (v1 + 1) [false, false] (R))))))))))))), .A⟩ := by
  have hn : 0 + ((v0 + 4) * 2 + (9 + (0 + ((v0 + 3) * 2 + (5))))) = 4 * v0 + 28 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_027_p0 _ _ _) (steps_seq trans (cross_r trans meet_027_p1 (v0 + 4) _ _) (steps_seq trans (meet_027_p2 _ _ _ _) (steps_seq trans (meet_027_p3 _ _ _) (steps_seq trans (cross_l trans meet_027_p4 (v0 + 3) _ _) (meet_027_p5 _)))))))

theorem meet_028_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨L, cons false (cons true (cons false (cons true (cons true (rep (v1 + 4) [true, false] (R)))))), .A⟩ = some ⟨cons false (cons false (cons true (cons true (cons true (cons true (L)))))), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_028_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_028_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_028_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v1 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_028_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_028_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_028_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 11 ⟨cons true (cons false (cons false (cons true (cons true (cons true (cons true (rep (v0 + 2) [false, false] (L)))))))), cons true (R), .C⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (R)))))))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 28 (first used at step 5009): `L (00)^(v0+2)  A>  0 1 0 1^2 (10)^(v1+4) 1^2 0^2 R` reaches `L (00)^(v0)  A>  0 1 0^3 1^2 0^4 1 (01)^(v1+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_028 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 36) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (rep (v1 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))), .A⟩ := by
  have hn : 6 + (0 + ((v1 + 3) * 2 + (9 + (0 + ((v1 + 2) * 2 + (11)))))) = 4 * v1 + 36 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_028_p0 _ _ _) (steps_seq trans (meet_028_p1 _ _ _) (steps_seq trans (cross_r trans meet_028_p2 (v1 + 3) _ _) (steps_seq trans (meet_028_p3 _ _ _) (steps_seq trans (meet_028_p4 _ _ _) (steps_seq trans (cross_l trans meet_028_p5 (v1 + 2) _ _) (meet_028_p6 _ _ _))))))))

theorem meet_029_p0 : ∀ v0 v1 : Nat, ∀ L R : Tape, steps 25 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (rep (v1 + 2) [false, false] (R))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (rep (v1 + 1) [false, false] (R)))))))))))))))), .A⟩ := fun _ _ _ _ => rfl

/-- Rule 29 (first used at step 5054): `L (00)^(v0+2) 0  A>  0 (10)^2 1^2 0 1^2 (00)^(v1+2) R` reaches `L (00)^(v0+1)  A>  0 (10)^4 0 1 0^2 1^2 (00)^(v1+1) R`, the next left turn. -/
theorem meet_029 (v0 v1 : Nat) (L R : Tape) :
    steps (25) ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (rep (v1 + 2) [false, false] (R))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (rep (v1 + 1) [false, false] (R)))))))))))))))), .A⟩ := by
  have hn : 25 = 25 := by omega
  exact steps_congr trans hn ((meet_029_p0 _ _ _ _))

theorem meet_030_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 4) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 4) [true, false] (R)) = rep (v1 + 4) [false, true] (cons false (R)) from
    rep_rotate (v1 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_030_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_030_p2 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_030_p3 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_030_p4 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨rep (v0 + 2) [false, false] (L), cons true (R), .C⟩ = some ⟨cons false (rep (v0) [false, false] (L)), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 30 (first used at step 5079): `L (00)^(v0+2)  A>  0 (10)^(v1+4) 0 R` reaches `L (00)^(v0) 0  A>  0 1 0 1 (01)^(v1+4) 1 R`, the next left turn. -/
theorem meet_030 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 21) ⟨rep (v0 + 2) [false, false] (L), cons false (rep (v1 + 4) [true, false] (cons false (R))), .A⟩ = some ⟨cons false (rep (v0) [false, false] (L)), cons false (cons true (cons false (cons true (rep (v1 + 4) [false, true] (cons true (R)))))), .A⟩ := by
  have hn : 0 + ((v1 + 4) * 2 + (2 + ((v1 + 4) * 2 + (3)))) = 4 * v1 + 21 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_030_p0 _ _ _) (steps_seq trans (cross_r trans meet_030_p1 (v1 + 4) _ _) (steps_seq trans (meet_030_p2 _ _) (steps_seq trans (cross_l trans meet_030_p3 (v1 + 4) _ _) (meet_030_p4 _ _ _))))))

theorem meet_031_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 1 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons true (L), rep (v1 + 4) [true, false] (R), .B⟩ := fun _ _ _ => rfl
theorem meet_031_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .B⟩ = some ⟨app [] (app [true, true] L), R, .B⟩ := fun _ _ => rfl
theorem meet_031_p2 : ∀ L R : Tape, steps 8 ⟨L, cons true (cons true (cons true (cons false (cons false (R))))), .B⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 31 (first used at step 5100): `L (00)^(v0+2) 0  A>  0 (10)^(v1+4) 1^3 0^2 R` reaches `L (00)^(v0+2) 0 1 (11)^(v1+4)  A>  1^2 0 1^2 R`, the next left turn. -/
theorem meet_031 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 17) ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (rep (v1 + 4) [true, false] (cons true (cons true (cons true (cons false (cons false (R))))))), .A⟩ = some ⟨rep (v1 + 4) [true, true] (cons true (cons false (rep (v0 + 2) [false, false] (L)))), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 1 + ((v1 + 4) * 2 + (8)) = 2 * v1 + 17 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_031_p0 _ _ _) (steps_seq trans (cross_r trans meet_031_p1 (v1 + 4) _ _) (meet_031_p2 _ _))))

theorem meet_032_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 30 ⟨cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L)))))), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))), .A⟩ = some ⟨cons true (rep (v1 + 1) [true, true] (L)), cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))))), .F⟩ := fun _ _ _ => rfl
theorem meet_032_p1 : ∀ L R : Tape, steps 1 ⟨cons true (L), cons true (R), .F⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_032_p2 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_032_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 32 (first used at step 5131): `L (00)^(v0+2) 0 (11)^(v1+2) 1 0^2 1^2  A>  0 1 0 1^2 (10)^2 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^4 1 0 1^2 0^4 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_032 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 36) ⟨cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L)))))))), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))))))), .A⟩ := by
  have hn : 30 + (1 + ((v1 + 1) * 2 + (3))) = 2 * v1 + 36 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_032_p0 _ _ _) (steps_seq trans (meet_032_p1 _ _) (steps_seq trans (cross_l trans meet_032_p2 (v1 + 1) _ _) (meet_032_p3 _ _ _)))))

theorem meet_033_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 4) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 4) [true, false] (R)) = rep (v1 + 4) [false, true] (cons false (R)) from
    rep_rotate (v1 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_033_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_033_p2 : ∀ v1 v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 4) [true, true] (L), cons false (cons true (cons true (rep (v2 + 2) [false, false] (R)))), .A⟩ = some ⟨cons true (rep (v1 + 3) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R))))))), .C⟩ := fun _ _ _ _ => rfl
theorem meet_033_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 3) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 3) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 3) [true, true] (L)) = rep (v1 + 3) [true, true] (cons true (L)) from
    rep_rotate (v1 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_033_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_033_p5 : ∀ v0 : Nat, ∀ L R : Tape, steps 5 ⟨cons true (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 33 (first used at step 5173): `L (00)^(v0+2)  A>  0 (10)^(v1+4) 1^2 (00)^(v2+2) R` reaches `L (00)^(v0)  A>  0 1 0^3 1 (01)^(v1+3) 1 0^2 1^2 (00)^(v2+1) R`, the next left turn. -/
theorem meet_033 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (4 * v1 + 28) ⟨rep (v0 + 2) [false, false] (L), cons false (rep (v1 + 4) [true, false] (cons true (cons true (rep (v2 + 2) [false, false] (R))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (rep (v1 + 3) [false, true] (cons true (cons false (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R))))))))))))), .A⟩ := by
  have hn : 0 + ((v1 + 4) * 2 + (9 + (0 + ((v1 + 3) * 2 + (5))))) = 4 * v1 + 28 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_033_p0 _ _ _) (steps_seq trans (cross_r trans meet_033_p1 (v1 + 4) _ _) (steps_seq trans (meet_033_p2 _ _ _ _) (steps_seq trans (meet_033_p3 _ _ _) (steps_seq trans (cross_l trans meet_033_p4 (v1 + 3) _ _) (meet_033_p5 _ _ _)))))))

theorem meet_034_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 7 ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (rep (v1 + 4) [true, false] (R))))))), .A⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (L))))))), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_034_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_034_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_034_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v1 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_034_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_034_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_034_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 11 ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (rep (v0 + 2) [false, false] (L)))))))))), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (R)))))))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 34 (first used at step 5214): `L (00)^(v0+2) 0  A>  0 (10)^2 1 (10)^(v1+4) 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 (10)^4 0^2 1 (01)^(v1+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_034 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 37) ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (cons true (cons false (cons true (cons false (cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (rep (v1 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))), .A⟩ := by
  have hn : 7 + (0 + ((v1 + 3) * 2 + (9 + (0 + ((v1 + 2) * 2 + (11)))))) = 4 * v1 + 37 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_034_p0 _ _ _) (steps_seq trans (meet_034_p1 _ _ _) (steps_seq trans (cross_r trans meet_034_p2 (v1 + 3) _ _) (steps_seq trans (meet_034_p3 _ _ _) (steps_seq trans (meet_034_p4 _ _ _) (steps_seq trans (cross_l trans meet_034_p5 (v1 + 2) _ _) (meet_034_p6 _ _ _))))))))

theorem meet_035_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 4) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 4) [true, false] (R)) = rep (v1 + 4) [false, true] (cons false (R)) from
    rep_rotate (v1 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_035_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_035_p2 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_035_p3 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_035_p4 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨rep (v0 + 2) [false, false] (L), cons true (R), .C⟩ = some ⟨cons false (rep (v0) [false, false] (L)), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 35 (first used at step 5255): `L (00)^(v0+2)  A>  0 (10)^(v1+4) 0^2 R` reaches `L (00)^(v0) 0  A>  0 1 0 1 (01)^(v1+4) 1 0 R`, the next left turn. -/
theorem meet_035 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 21) ⟨rep (v0 + 2) [false, false] (L), cons false (rep (v1 + 4) [true, false] (cons false (cons false (R)))), .A⟩ = some ⟨cons false (rep (v0) [false, false] (L)), cons false (cons true (cons false (cons true (rep (v1 + 4) [false, true] (cons true (cons false (R))))))), .A⟩ := by
  have hn : 0 + ((v1 + 4) * 2 + (2 + ((v1 + 4) * 2 + (3)))) = 4 * v1 + 21 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_035_p0 _ _ _) (steps_seq trans (cross_r trans meet_035_p1 (v1 + 4) _ _) (steps_seq trans (meet_035_p2 _ _) (steps_seq trans (cross_l trans meet_035_p3 (v1 + 4) _ _) (meet_035_p4 _ _ _))))))

theorem meet_036_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 4) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 4) [true, false] (R)) = rep (v1 + 4) [false, true] (cons false (R)) from
    rep_rotate (v1 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_036_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_036_p2 : ∀ v2 : Nat, ∀ L R : Tape, steps 3 ⟨L, cons false (cons true (rep (v2 + 4) [true, false] (R))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_036_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_036_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_036_p5 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_036_p6 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_036_p7 : ∀ L R : Tape, steps 3 ⟨cons true (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons false (cons false (cons true (R)))), .D⟩ := fun _ _ => rfl
theorem meet_036_p8 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 4) [true, true] (L)), R, .D⟩ = some ⟨rep (v1 + 4) [true, true] (cons true (L)), R, .D⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 4) [true, true] (L)) = rep (v1 + 4) [true, true] (cons true (L)) from
    rep_rotate (v1 + 4) [true] [true, true] [true, true] rfl (L)]
theorem meet_036_p9 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_036_p10 : ∀ v0 : Nat, ∀ L R : Tape, steps 9 ⟨cons true (cons false (cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L)))))))), cons true (R), .D⟩ = some ⟨rep (v0 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_036_p11 : ∀ R : Tape, steps 3 ⟨blank, cons true (R), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ => rfl

/-- Rule 36 (first used at step 5276): `0^inf (11)^(v0+2) 1 0^2 1^2 0  A>  0 (10)^(v1+4) 1 (10)^(v2+4) 1^2 0^2 R` reaches `0^inf  A>  0 1 0 1 (01)^(v0+1) 1 0^3 1 0^2 1 0 (10)^(v1+4) 0^2 1 (01)^(v2+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_036 (v0 v1 v2 : Nat) (R : Tape) :
    steps (2 * v0 + 4 * v1 + 4 * v2 + 55) ⟨cons false (cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (blank))))))), cons false (rep (v1 + 4) [true, false] (cons true (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (rep (v0 + 1) [false, true] (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (rep (v1 + 4) [true, false] (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))))))), .A⟩ := by
  have hn : 0 + ((v1 + 4) * 2 + (3 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (3 + (0 + ((v1 + 4) * 2 + (9 + ((v0 + 1) * 2 + (3))))))))))))) = 2 * v0 + 4 * v1 + 4 * v2 + 55 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_036_p0 _ _ _) (steps_seq trans (cross_r trans meet_036_p1 (v1 + 4) _ _) (steps_seq trans (meet_036_p2 _ _ _) (steps_seq trans (meet_036_p3 _ _ _) (steps_seq trans (cross_r trans meet_036_p1 (v2 + 3) _ _) (steps_seq trans (meet_036_p4 _ _ _) (steps_seq trans (meet_036_p5 _ _ _) (steps_seq trans (cross_l trans meet_036_p6 (v2 + 2) _ _) (steps_seq trans (meet_036_p7 _ _) (steps_seq trans (meet_036_p8 _ _ _) (steps_seq trans (cross_l trans meet_036_p9 (v1 + 4) _ _) (steps_seq trans (meet_036_p10 _ _ _) (steps_seq trans (cross_l trans meet_036_p6 (v0 + 1) _ _) (meet_036_p11 _)))))))))))))))

theorem meet_037_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨L, cons true (cons true (cons false (cons true (rep (v1 + 2) [true, true] (R))))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (L)))), rep (v1 + 2) [true, true] (R), .A⟩ := fun _ _ _ => rfl
theorem meet_037_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_037_p2 : ∀ v1 : Nat, ∀ L R : Tape, steps 10 ⟨rep (v1 + 2) [false, false] (L), cons true (cons false (cons true (cons false (cons false (R))))), .A⟩ = some ⟨rep (v1 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 37 (first used at step 38359): `0^inf (11)^(v0+2) 1  A>  1^2 0 1 (11)^(v1+2) (10)^2 0 R` reaches `0^inf (11)^(v0+2) 1 0^2 1^2 (00)^(v1+1)  A>  0 (10)^2 1^2 R`, the next left turn. -/
theorem meet_037 (v0 v1 : Nat) (R : Tape) :
    steps (2 * v1 + 18) ⟨cons true (rep (v0 + 2) [true, true] (blank)), cons true (cons true (cons false (cons true (rep (v1 + 2) [true, true] (cons true (cons false (cons true (cons false (cons false (R)))))))))), .A⟩ = some ⟨rep (v1 + 1) [false, false] (cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (blank))))))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := by
  have hn : 4 + ((v1 + 2) * 2 + (10)) = 2 * v1 + 18 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_037_p0 _ _ _) (steps_seq trans (cross_r trans meet_037_p1 (v1 + 2) _ _) (meet_037_p2 _ _ _))))

theorem meet_038_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 8 ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons true (rep (v1 + 4) [true, false] (R)))))))), .A⟩ = some ⟨cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons true (L)))))))), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_038_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_038_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_038_p3 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_038_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_038_p5 : ∀ L R : Tape, steps 3 ⟨cons false (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ => rfl

/-- Rule 38 (first used at step 38469): `L (00)^(v0+2)  A>  0 (10)^2 1^2 (10)^(v1+4) 0^2 R` reaches `L (00)^(v0+2) 1^5  A>  1^2 0 1 (01)^(v1+3) 1 0 R`, the next left turn. -/
theorem meet_038 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 25) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons true (rep (v1 + 4) [true, false] (cons false (cons false (R)))))))))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (cons true (rep (v0 + 2) [false, false] (L)))))), cons true (cons true (cons false (cons true (rep (v1 + 3) [false, true] (cons true (cons false (R))))))), .A⟩ := by
  have hn : 8 + (0 + ((v1 + 3) * 2 + (2 + ((v1 + 3) * 2 + (3))))) = 4 * v1 + 25 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_038_p0 _ _ _) (steps_seq trans (meet_038_p1 _ _ _) (steps_seq trans (cross_r trans meet_038_p2 (v1 + 3) _ _) (steps_seq trans (meet_038_p3 _ _) (steps_seq trans (cross_l trans meet_038_p4 (v1 + 3) _ _) (meet_038_p5 _ _)))))))

theorem meet_039_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_039_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_039_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_039_p3 : ∀ L R : Tape, steps 21 ⟨L, cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))), .A⟩ = some ⟨cons true (L), cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))), .D⟩ := fun _ _ => rfl
theorem meet_039_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 3) [true, true] (L)), R, .D⟩ = some ⟨rep (v1 + 3) [true, true] (cons true (L)), R, .D⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 3) [true, true] (L)) = rep (v1 + 3) [true, true] (cons true (L)) from
    rep_rotate (v1 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_039_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_039_p6 : ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (cons true (L)))), cons true (R), .D⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 39 (first used at step 38502): `L (11)^(v0+2) 1  A>  1 (10)^(v1+4) 1 (10)^3 1^2 0^2 R` reaches `L (11)^(v0+2)  A>  1 (10)^2 (10)^(v1+3) 0^2 1 0 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_039 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 39) ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))), .A⟩ = some ⟨rep (v0 + 2) [true, true] (L), cons true (cons true (cons false (cons true (cons false (rep (v1 + 3) [true, false] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (21 + (0 + ((v1 + 3) * 2 + (4)))))) = 4 * v1 + 39 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_039_p0 _ _ _) (steps_seq trans (meet_039_p1 _ _ _) (steps_seq trans (cross_r trans meet_039_p2 (v1 + 3) _ _) (steps_seq trans (meet_039_p3 _ _) (steps_seq trans (meet_039_p4 _ _ _) (steps_seq trans (cross_l trans meet_039_p5 (v1 + 3) _ _) (meet_039_p6 _ _))))))))

theorem meet_040_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_040_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_040_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_040_p3 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_040_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_040_p5 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 40 (first used at step 38549): `L (11)^(v0+2)  A>  1 (10)^(v1+4) 0^2 R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+3) 1 0 R`, the next left turn. -/
theorem meet_040 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 19) ⟨rep (v0 + 2) [true, true] (L), cons true (rep (v1 + 4) [true, false] (cons false (cons false (R)))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 3) [false, true] (cons true (cons false (R))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (2 + ((v1 + 3) * 2 + (3))))) = 4 * v1 + 19 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_040_p0 _ _ _) (steps_seq trans (meet_040_p1 _ _ _) (steps_seq trans (cross_r trans meet_040_p2 (v1 + 3) _ _) (steps_seq trans (meet_040_p3 _ _) (steps_seq trans (cross_l trans meet_040_p4 (v1 + 3) _ _) (meet_040_p5 _ _ _)))))))

theorem meet_041_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v0 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_041_p1 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 3) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 3) [true, false] (R)) = rep (v0 + 3) [false, true] (cons false (R)) from
    rep_rotate (v0 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_041_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_041_p3 : ∀ L R : Tape, steps 17 ⟨L, cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))), .A⟩ = some ⟨cons true (L), cons true (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))), .D⟩ := fun _ _ => rfl
theorem meet_041_p4 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v0 + 3) [true, true] (L)), R, .D⟩ = some ⟨rep (v0 + 3) [true, true] (cons true (L)), R, .D⟩ := fun v0 L R => by
  simp only [steps_zero, show cons true (rep (v0 + 3) [true, true] (L)) = rep (v0 + 3) [true, true] (cons true (L)) from
    rep_rotate (v0 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_041_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_041_p6 : ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (cons true (L)))), cons true (R), .D⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 41 (first used at step 38580): `L 1^3  A>  1 (10)^(v0+4) 1 (10)^2 1^2 0^2 R` reaches `L 1^2  A>  1 (10)^2 (10)^(v0+3) 0^2 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_041 (v0 : Nat) (L R : Tape) :
    steps (4 * v0 + 35) ⟨cons true (cons true (cons true (L))), cons true (rep (v0 + 4) [true, false] (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨cons true (cons true (L)), cons true (cons true (cons false (cons true (cons false (rep (v0 + 3) [true, false] (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R)))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v0 + 3) * 2 + (17 + (0 + ((v0 + 3) * 2 + (4)))))) = 4 * v0 + 35 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_041_p0 _ _ _) (steps_seq trans (meet_041_p1 _ _ _) (steps_seq trans (cross_r trans meet_041_p2 (v0 + 3) _ _) (steps_seq trans (meet_041_p3 _ _) (steps_seq trans (meet_041_p4 _ _ _) (steps_seq trans (cross_l trans meet_041_p5 (v0 + 3) _ _) (meet_041_p6 _ _))))))))

theorem meet_042_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v0 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_042_p1 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 3) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 3) [true, false] (R)) = rep (v0 + 3) [false, true] (cons false (R)) from
    rep_rotate (v0 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_042_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_042_p3 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_042_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_042_p5 : ∀ L R : Tape, steps 3 ⟨cons false (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ => rfl

/-- Rule 42 (first used at step 38627): `L 1^2  A>  1 (10)^(v0+4) 0^2 R` reaches `L 1  A>  1^2 0 1 (01)^(v0+3) 1 0 R`, the next left turn. -/
theorem meet_042 (v0 : Nat) (L R : Tape) :
    steps (4 * v0 + 19) ⟨cons true (cons true (L)), cons true (rep (v0 + 4) [true, false] (cons false (cons false (R)))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons true (rep (v0 + 3) [false, true] (cons true (cons false (R))))))), .A⟩ := by
  have hn : 2 + (0 + ((v0 + 3) * 2 + (2 + ((v0 + 3) * 2 + (3))))) = 4 * v0 + 19 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_042_p0 _ _ _) (steps_seq trans (meet_042_p1 _ _ _) (steps_seq trans (cross_r trans meet_042_p2 (v0 + 3) _ _) (steps_seq trans (meet_042_p3 _ _) (steps_seq trans (cross_l trans meet_042_p4 (v0 + 3) _ _) (meet_042_p5 _ _)))))))

theorem meet_043_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v0 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_043_p1 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 3) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 3) [true, false] (R)) = rep (v0 + 3) [false, true] (cons false (R)) from
    rep_rotate (v0 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_043_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_043_p3 : ∀ L R : Tape, steps 13 ⟨L, cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons false (cons false (cons true (cons true (R))))))), .D⟩ := fun _ _ => rfl
theorem meet_043_p4 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v0 + 3) [true, true] (L)), R, .D⟩ = some ⟨rep (v0 + 3) [true, true] (cons true (L)), R, .D⟩ := fun v0 L R => by
  simp only [steps_zero, show cons true (rep (v0 + 3) [true, true] (L)) = rep (v0 + 3) [true, true] (cons true (L)) from
    rep_rotate (v0 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_043_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_043_p6 : ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (cons true (L)))), cons true (R), .D⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 43 (first used at step 38662): `L 1  A>  1 (10)^(v0+4) 1^2 0 1^2 0^2 R` reaches `L  A>  1 (10)^2 (10)^(v0+3) 0 1 0^2 1^2 R`, the next left turn. -/
theorem meet_043 (v0 : Nat) (L R : Tape) :
    steps (4 * v0 + 31) ⟨cons true (L), cons true (rep (v0 + 4) [true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .A⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (rep (v0 + 3) [true, false] (cons false (cons true (cons false (cons false (cons true (cons true (R)))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v0 + 3) * 2 + (13 + (0 + ((v0 + 3) * 2 + (4)))))) = 4 * v0 + 31 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_043_p0 _ _ _) (steps_seq trans (meet_043_p1 _ _ _) (steps_seq trans (cross_r trans meet_043_p2 (v0 + 3) _ _) (steps_seq trans (meet_043_p3 _ _) (steps_seq trans (meet_043_p4 _ _ _) (steps_seq trans (cross_l trans meet_043_p5 (v0 + 3) _ _) (meet_043_p6 _ _))))))))

theorem meet_044_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_044_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_044_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_044_p3 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_044_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_044_p5 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [false, false] (L))), cons true (R), .C⟩ = some ⟨cons false (rep (v0 + 1) [false, false] (L)), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 44 (first used at step 38709): `L (00)^(v0+2)  A>  1 (10)^(v1+4) 0 R` reaches `L (00)^(v0+1) 0  A>  0 1 0 1 (01)^(v1+3) 1 R`, the next left turn. -/
theorem meet_044 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 19) ⟨rep (v0 + 2) [false, false] (L), cons true (rep (v1 + 4) [true, false] (cons false (R))), .A⟩ = some ⟨cons false (rep (v0 + 1) [false, false] (L)), cons false (cons true (cons false (cons true (rep (v1 + 3) [false, true] (cons true (R)))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (2 + ((v1 + 3) * 2 + (3))))) = 4 * v1 + 19 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_044_p0 _ _ _) (steps_seq trans (meet_044_p1 _ _ _) (steps_seq trans (cross_r trans meet_044_p2 (v1 + 3) _ _) (steps_seq trans (meet_044_p3 _ _) (steps_seq trans (cross_l trans meet_044_p4 (v1 + 3) _ _) (meet_044_p5 _ _ _)))))))

theorem meet_045_p0 : ∀ v0 v1 : Nat, ∀ L R : Tape, steps 24 ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (rep (v1 + 2) [false, false] (R)))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons true (rep (v1 + 1) [false, false] (R)))))))))))))))), .A⟩ := fun _ _ _ _ => rfl

/-- Rule 45 (first used at step 38797): `L (00)^(v0+2)  A>  0 1 0 1^3 0 1^2 (00)^(v1+2) R` reaches `L (00)^(v0)  A>  0 1 0^3 1^2 0^3 1 0^2 1^2 (00)^(v1+1) R`, the next left turn. -/
theorem meet_045 (v0 v1 : Nat) (L R : Tape) :
    steps (24) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (rep (v1 + 2) [false, false] (R)))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons true (rep (v1 + 1) [false, false] (R)))))))))))))))), .A⟩ := by
  have hn : 24 = 24 := by omega
  exact steps_congr trans hn ((meet_045_p0 _ _ _ _))

theorem meet_046_p0 : ∀ L R : Tape, steps 25 ⟨cons false (cons false (cons false (L))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))), .A⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R))))))))))))))), .A⟩ := fun _ _ => rfl

/-- Rule 46 (first used at step 38830): `L 0^3  A>  0 (10)^2 1^2 0 1^2 0^3 R` reaches `L  A>  0 (10)^4 0 1 0^2 1^2 0 R`, the next left turn. -/
theorem meet_046 (L R : Tape) :
    steps (25) ⟨cons false (cons false (cons false (L))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons false (R))))))))))))), .A⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (cons false (R)))))))))))))))), .A⟩ := by
  have hn : 25 = 25 := by omega
  exact steps_congr trans hn ((meet_046_p0 _ _))

theorem meet_047_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 4) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 4) [true, false] (R)) = rep (v1 + 4) [false, true] (cons false (R)) from
    rep_rotate (v1 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_047_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_047_p2 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_047_p3 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_047_p4 : ∀ L R : Tape, steps 5 ⟨cons true (cons true (cons false (cons false (cons true (L))))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (cons true (R)))))), .A⟩ := fun _ _ => rfl

/-- Rule 47 (first used at step 38855): `L (11)^(v0+2) 1 0^2 1^2  A>  0 (10)^(v1+4) 0 R` reaches `L (11)^(v0+2)  A>  1 (10)^2 1 (01)^(v1+4) 1 R`, the next left turn. -/
theorem meet_047 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 23) ⟨cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L)))))), cons false (rep (v1 + 4) [true, false] (cons false (R))), .A⟩ = some ⟨rep (v0 + 2) [true, true] (L), cons true (cons true (cons false (cons true (cons false (cons true (rep (v1 + 4) [false, true] (cons true (R)))))))), .A⟩ := by
  have hn : 0 + ((v1 + 4) * 2 + (2 + ((v1 + 4) * 2 + (5)))) = 4 * v1 + 23 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_047_p0 _ _ _) (steps_seq trans (cross_r trans meet_047_p1 (v1 + 4) _ _) (steps_seq trans (meet_047_p2 _ _) (steps_seq trans (cross_l trans meet_047_p3 (v1 + 4) _ _) (meet_047_p4 _ _))))))

theorem meet_048_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_048_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_048_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_048_p3 : ∀ L R : Tape, steps 9 ⟨L, cons false (cons true (cons true (cons true (cons false (cons false (R)))))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 48 (first used at step 38878): `L (11)^(v0+2)  A>  1 (10)^(v1+4) 1^3 0^2 R` reaches `L (11)^(v0+2) 0^2 (11)^(v1+3) 1  A>  1^2 0 1^2 R`, the next left turn. -/
theorem meet_048 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 17) ⟨rep (v0 + 2) [true, true] (L), cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons true (cons false (cons false (R))))))), .A⟩ = some ⟨cons true (rep (v1 + 3) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (L))))), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (9))) = 2 * v1 + 17 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_048_p0 _ _ _) (steps_seq trans (meet_048_p1 _ _ _) (steps_seq trans (cross_r trans meet_048_p2 (v1 + 3) _ _) (meet_048_p3 _ _)))))

theorem meet_049_p0 : ∀ L R : Tape, steps 16 ⟨L, cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (L)))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := fun _ _ => rfl

/-- Rule 49 (first used at step 38899): `L (11)^(v0+2) 1  A>  1^2 0 1^3 (10)^2 0 R` reaches `L (11)^(v0+2) 1 0^2 1^2  A>  0 (10)^2 1^2 R`, the next left turn. -/
theorem meet_049 (v0 : Nat) (L R : Tape) :
    steps (16) ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L)))))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := by
  have hn : 16 = 16 := by omega
  exact steps_congr trans hn ((meet_049_p0 _ _))

theorem meet_050_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 6 ⟨L, cons false (cons true (cons false (cons true (cons false (rep (v0 + 2) [true, true] (R)))))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (cons true (cons true (L)))))), cons true (rep (v0 + 1) [true, true] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_050_p1 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons true (rep (v0 + 1) [true, true] (R)), .A⟩ = some ⟨L, rep (v0 + 1) [true, true] (cons true (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons true (rep (v0 + 1) [true, true] (R)) = rep (v0 + 1) [true, true] (cons true (R)) from
    rep_rotate (v0 + 1) [true] [true, true] [true, true] rfl (R)]
theorem meet_050_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_050_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 6 ⟨rep (v0 + 1) [false, false] (L), cons true (cons false (cons false (R))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 50 (first used at step 38915): `L 1^2  A>  0 (10)^2 (11)^(v0+2) 0^2 R` reaches `L 1^8 (00)^(v0)  A>  0 1 0 1^2 R`, the next left turn. -/
theorem meet_050 (v0 : Nat) (L R : Tape) :
    steps (2 * v0 + 14) ⟨cons true (cons true (L)), cons false (cons true (cons false (cons true (cons false (rep (v0 + 2) [true, true] (cons false (cons false (R)))))))), .A⟩ = some ⟨rep (v0) [false, false] (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (L))))))))), cons false (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 6 + (0 + ((v0 + 1) * 2 + (6))) = 2 * v0 + 14 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_050_p0 _ _ _) (steps_seq trans (meet_050_p1 _ _ _) (steps_seq trans (cross_r trans meet_050_p2 (v0 + 1) _ _) (meet_050_p3 _ _ _)))))

theorem meet_051_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨L, cons false (cons true (cons false (rep (v1 + 2) [true, true] (R)))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (L)))), cons true (rep (v1 + 1) [true, true] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_051_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons true (rep (v1 + 1) [true, true] (R)), .A⟩ = some ⟨L, rep (v1 + 1) [true, true] (cons true (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 1) [true, true] (R)) = rep (v1 + 1) [true, true] (cons true (R)) from
    rep_rotate (v1 + 1) [true] [true, true] [true, true] rfl (R)]
theorem meet_051_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_051_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨rep (v1 + 1) [false, false] (L), cons true (cons false (cons false (R))), .A⟩ = some ⟨rep (v1) [false, false] (L), cons false (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 51 (first used at step 38929): `L (11)^(v0+2)  A>  0 1 0 (11)^(v1+2) 0^2 R` reaches `L (11)^(v0+2) 1^4 (00)^(v1)  A>  0 1 0 1^2 R`, the next left turn. -/
theorem meet_051 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 12) ⟨rep (v0 + 2) [true, true] (L), cons false (cons true (cons false (rep (v1 + 2) [true, true] (cons false (cons false (R)))))), .A⟩ = some ⟨rep (v1) [false, false] (cons true (cons true (cons true (cons true (rep (v0 + 2) [true, true] (L)))))), cons false (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 4 + (0 + ((v1 + 1) * 2 + (6))) = 2 * v1 + 12 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_051_p0 _ _ _) (steps_seq trans (meet_051_p1 _ _ _) (steps_seq trans (cross_r trans meet_051_p2 (v1 + 1) _ _) (meet_051_p3 _ _ _)))))

theorem meet_052_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨L, cons false (cons true (cons false (rep (v1 + 2) [true, true] (R)))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (L)))), cons true (rep (v1 + 1) [true, true] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_052_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons true (rep (v1 + 1) [true, true] (R)), .A⟩ = some ⟨L, rep (v1 + 1) [true, true] (cons true (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 1) [true, true] (R)) = rep (v1 + 1) [true, true] (cons true (R)) from
    rep_rotate (v1 + 1) [true] [true, true] [true, true] rfl (R)]
theorem meet_052_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_052_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_052_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_052_p5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_052_p6 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_052_p7 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_052_p8 : ∀ v1 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v1 + 1) [false, false] (L))), cons true (R), .C⟩ = some ⟨cons false (rep (v1) [false, false] (L)), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 52 (first used at step 38941): `L (11)^(v0+2)  A>  0 1 0 (11)^(v1+2) (10)^(v2+4) 0^2 R` reaches `L (11)^(v0+2) 1^4 (00)^(v1) 0  A>  0 1 0 1 (01)^(v2+3) 1 0 R`, the next left turn. -/
theorem meet_052 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 25) ⟨rep (v0 + 2) [true, true] (L), cons false (cons true (cons false (rep (v1 + 2) [true, true] (rep (v2 + 4) [true, false] (cons false (cons false (R))))))), .A⟩ = some ⟨cons false (rep (v1) [false, false] (cons true (cons true (cons true (cons true (rep (v0 + 2) [true, true] (L))))))), cons false (cons true (cons false (cons true (rep (v2 + 3) [false, true] (cons true (cons false (R))))))), .A⟩ := by
  have hn : 4 + (0 + ((v1 + 1) * 2 + (2 + (0 + ((v2 + 3) * 2 + (2 + ((v2 + 3) * 2 + (3)))))))) = 2 * v1 + 4 * v2 + 25 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_052_p0 _ _ _) (steps_seq trans (meet_052_p1 _ _ _) (steps_seq trans (cross_r trans meet_052_p2 (v1 + 1) _ _) (steps_seq trans (meet_052_p3 _ _ _) (steps_seq trans (meet_052_p4 _ _ _) (steps_seq trans (cross_r trans meet_052_p5 (v2 + 3) _ _) (steps_seq trans (meet_052_p6 _ _) (steps_seq trans (cross_l trans meet_052_p7 (v2 + 3) _ _) (meet_052_p8 _ _ _))))))))))

theorem meet_053_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 1 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons true (L), rep (v1 + 4) [true, false] (R), .B⟩ := fun _ _ _ => rfl
theorem meet_053_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .B⟩ = some ⟨app [] (app [true, true] L), R, .B⟩ := fun _ _ => rfl
theorem meet_053_p2 : ∀ L R : Tape, steps 12 ⟨L, cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))), .B⟩ = some ⟨L, cons true (cons false (cons true (cons false (cons false (cons true (cons true (R))))))), .D⟩ := fun _ _ => rfl
theorem meet_053_p3 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_053_p4 : ∀ v0 : Nat, ∀ L R : Tape, steps 4 ⟨cons true (cons false (rep (v0 + 2) [false, false] (L))), cons true (R), .D⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 53 (first used at step 38970): `L (00)^(v0+2) 0  A>  0 (10)^(v1+4) 1^2 0 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 (10)^2 (10)^(v1+4) 0 1 0^2 1^2 R`, the next left turn. -/
theorem meet_053 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 33) ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (rep (v1 + 4) [true, false] (cons false (cons true (cons false (cons false (cons true (cons true (R)))))))))))), .A⟩ := by
  have hn : 1 + ((v1 + 4) * 2 + (12 + ((v1 + 4) * 2 + (4)))) = 4 * v1 + 33 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_053_p0 _ _ _) (steps_seq trans (cross_r trans meet_053_p1 (v1 + 4) _ _) (steps_seq trans (meet_053_p2 _ _) (steps_seq trans (cross_l trans meet_053_p3 (v1 + 4) _ _) (meet_053_p4 _ _ _))))))

theorem meet_054_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 4) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 4) [true, false] (R)) = rep (v1 + 4) [false, true] (cons false (R)) from
    rep_rotate (v1 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_054_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_054_p2 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_054_p3 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_054_p4 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 54 (first used at step 39003): `L (11)^(v0+2) 0^2  A>  0 (10)^(v1+4) 0 R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+4) 1 R`, the next left turn. -/
theorem meet_054 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 21) ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons false (rep (v1 + 4) [true, false] (cons false (R))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 4) [false, true] (cons true (R)))))), .A⟩ := by
  have hn : 0 + ((v1 + 4) * 2 + (2 + ((v1 + 4) * 2 + (3)))) = 4 * v1 + 21 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_054_p0 _ _ _) (steps_seq trans (cross_r trans meet_054_p1 (v1 + 4) _ _) (steps_seq trans (meet_054_p2 _ _) (steps_seq trans (cross_l trans meet_054_p3 (v1 + 4) _ _) (meet_054_p4 _ _ _))))))

theorem meet_055_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_055_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_055_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_055_p3 : ∀ L R : Tape, steps 9 ⟨L, cons false (cons true (cons true (cons true (cons false (cons false (R)))))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 55 (first used at step 39032): `L (11)^(v0+2) 1  A>  1 (10)^(v1+4) 1^3 0^2 R` reaches `L (11)^(v0+2) 1 0^2 (11)^(v1+3) 1  A>  1^2 0 1^2 R`, the next left turn. -/
theorem meet_055 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 17) ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons true (cons false (cons false (R))))))), .A⟩ = some ⟨cons true (rep (v1 + 3) [true, true] (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L)))))), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (9))) = 2 * v1 + 17 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_055_p0 _ _ _) (steps_seq trans (meet_055_p1 _ _ _) (steps_seq trans (cross_r trans meet_055_p2 (v1 + 3) _ _) (meet_055_p3 _ _)))))

theorem meet_056_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨L, cons true (cons true (cons false (rep (v1 + 2) [true, true] (R)))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (L)))), cons true (rep (v1 + 1) [true, true] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_056_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons true (rep (v1 + 1) [true, true] (R)), .A⟩ = some ⟨L, rep (v1 + 1) [true, true] (cons true (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 1) [true, true] (R)) = rep (v1 + 1) [true, true] (cons true (R)) from
    rep_rotate (v1 + 1) [true] [true, true] [true, true] rfl (R)]
theorem meet_056_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_056_p3 : ∀ v1 : Nat, ∀ L : Tape, steps 6 ⟨rep (v1 + 1) [false, false] (L), cons true (blank), .A⟩ = some ⟨rep (v1) [false, false] (L), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ := fun _ _ => rfl

/-- Rule 56 (first used at step 39055): `L (11)^(v0+2) 1  A>  1^2 0 (11)^(v1+2) 0^inf` reaches `L (11)^(v0+2) 1 0^2 1^2 (00)^(v1)  A>  0 1 0 1^2 0^inf`, the next left turn. -/
theorem meet_056 (v0 v1 : Nat) (L : Tape) :
    steps (2 * v1 + 12) ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (cons true (cons false (rep (v1 + 2) [true, true] (blank)))), .A⟩ = some ⟨rep (v1) [false, false] (cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L))))))), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ := by
  have hn : 4 + (0 + ((v1 + 1) * 2 + (6))) = 2 * v1 + 12 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_056_p0 _ _ _) (steps_seq trans (meet_056_p1 _ _ _) (steps_seq trans (cross_r trans meet_056_p2 (v1 + 1) _ _) (meet_056_p3 _ _)))))

theorem meet_057_p0 : ∀ v0 : Nat, ∀ L : Tape, steps 16 ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (blank))))))))))), .A⟩ := fun _ _ => rfl

/-- Rule 57 (first used at step 39073): `L (00)^(v0+2)  A>  0 1 0 1^2 0^inf` reaches `L (00)^(v0)  A>  0 1 0^3 1^2 0^2 1^2 0^inf`, the next left turn. -/
theorem meet_057 (v0 : Nat) (L : Tape) :
    steps (16) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (blank))))))))))), .A⟩ := by
  have hn : 16 = 16 := by omega
  exact steps_congr trans hn ((meet_057_p0 _ _))

theorem meet_058_p0 : ∀ L R : Tape, steps 23 ⟨cons true (L), cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))), .A⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R))))))))))))), .A⟩ := fun _ _ => rfl

/-- Rule 58 (first used at step 39098): `L 1  A>  1 (10)^2 1^2 0 1^2 0^2 R` reaches `L  A>  1 (10)^3 0 1 0^2 1^2 R`, the next left turn. -/
theorem meet_058 (L R : Tape) :
    steps (23) ⟨cons true (L), cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))), .A⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R))))))))))))), .A⟩ := by
  have hn : 23 = 23 := by omega
  exact steps_congr trans hn ((meet_058_p0 _ _))

theorem meet_059_p0 : ∀ L R : Tape, steps 15 ⟨cons false (L), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))))), .A⟩ := fun _ _ => rfl

/-- Rule 59 (first used at step 39121): `L 0^2  A>  1 (10)^3 0 R` reaches `L 0  A>  0 (10)^3 1^2 R`, the next left turn. -/
theorem meet_059 (L R : Tape) :
    steps (15) ⟨cons false (cons false (L)), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨cons false (L), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))))), .A⟩ := by
  have hn : 15 = 15 := by omega
  exact steps_congr trans hn ((meet_059_p0 _ _))

theorem meet_060_p0 : ∀ L R : Tape, steps 15 ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (R)))))))))))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (cons true (cons true (cons true (L))))))), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 60 (first used at step 39136): `L 0  A>  0 (10)^3 1^3 0^2 R` reaches `L 0 1^7  A>  1^2 0 1^2 R`, the next left turn. -/
theorem meet_060 (L R : Tape) :
    steps (15) ⟨cons false (L), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons false (R)))))))))))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (L)))))))), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 15 = 15 := by omega
  exact steps_congr trans hn ((meet_060_p0 _ _))

theorem meet_061_p0 : ∀ v2 : Nat, ∀ L : Tape, steps 21 ⟨cons false (cons false (cons true (cons true (cons false (cons false (cons true (rep (v2 + 2) [true, true] (L)))))))), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ = some ⟨rep (v2 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (blank)))))))))))))))), .C⟩ := fun _ _ => rfl
theorem meet_061_p1 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_061_p2 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨cons false (cons true (rep (v1 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons true (R))))), .C⟩ := fun _ _ _ => rfl
theorem meet_061_p3 : ∀ L R : Tape, steps 3 ⟨cons false (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ => rfl

/-- Rule 61 (first used at step 39165): `L (11)^(v0+2) 1 0^2 (11)^(v1+2) 1 0 (11)^(v2+2) 1 0^2 1^2 0^2  A>  0 1 0 1^2 0^inf` reaches `L (11)^(v0+2)  A>  1^2 0 1 (01)^(v1+1) 1 0^2 1 (01)^(v2+1) 1 0^3 1 0^4 1^2 0^2 1^2 0^inf`, the next left turn. -/
theorem meet_061 (v0 v1 v2 : Nat) (L : Tape) :
    steps (2 * v1 + 2 * v2 + 32) ⟨cons false (cons false (cons true (cons true (cons false (cons false (cons true (rep (v2 + 2) [true, true] (cons false (cons true (rep (v1 + 2) [true, true] (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L))))))))))))))), cons false (cons true (cons false (cons true (cons true (blank))))), .A⟩ = some ⟨rep (v0 + 2) [true, true] (L), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons true (rep (v2 + 1) [false, true] (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (blank))))))))))))))))))))))))), .A⟩ := by
  have hn : 21 + ((v2 + 1) * 2 + (4 + ((v1 + 1) * 2 + (3)))) = 2 * v1 + 2 * v2 + 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_061_p0 _ _) (steps_seq trans (cross_l trans meet_061_p1 (v2 + 1) _ _) (steps_seq trans (meet_061_p2 _ _ _) (steps_seq trans (cross_l trans meet_061_p1 (v1 + 1) _ _) (meet_061_p3 _ _))))))

theorem meet_062_p0 : ∀ v3 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v3 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v3 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_062_p1 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v3 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v3 + 3) [false, true] (cons false (R)), .A⟩ := fun v3 L R => by
  simp only [steps_zero, show cons false (rep (v3 + 3) [true, false] (R)) = rep (v3 + 3) [false, true] (cons false (R)) from
    rep_rotate (v3 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_062_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_062_p3 : ∀ v3 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v3 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v3 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_062_p4 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v3 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v3 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v3 L R => by
  simp only [steps_zero, show cons true (rep (v3 + 2) [true, true] (L)) = rep (v3 + 2) [true, true] (cons true (L)) from
    rep_rotate (v3 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_062_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_062_p6 : ∀ v2 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (rep (v2 + 2) [true, true] (L)))), cons true (R), .C⟩ = some ⟨cons true (rep (v2) [true, true] (L)), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_062_p7 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2) [true, true] (L)) = rep (v2) [true, true] (cons true (L)) from
    rep_rotate (v2) [true] [true, true] [true, true] rfl (L)]
theorem meet_062_p8 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_062_p9 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 62 (first used at step 39207): `L (11)^(v0+2) 0^2 (11)^(v1+2) 1 0^2 (11)^(v2+2)  A>  1 (10)^(v3+4) 1^2 0^2 R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+1) 1 0^4 1 (01)^(v2) 1 0^4 1 (01)^(v3+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_062 (v0 v1 v2 v3 : Nat) (L R : Tape) :
    steps (2 * v1 + 2 * v2 + 4 * v3 + 38) ⟨rep (v2 + 2) [true, true] (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (L)))))))), cons true (rep (v3 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v2) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v3 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v3 + 3) * 2 + (9 + (0 + ((v3 + 2) * 2 + (6 + (0 + ((v2) * 2 + (6 + ((v1 + 1) * 2 + (3))))))))))) = 2 * v1 + 2 * v2 + 4 * v3 + 38 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_062_p0 _ _ _) (steps_seq trans (meet_062_p1 _ _ _) (steps_seq trans (cross_r trans meet_062_p2 (v3 + 3) _ _) (steps_seq trans (meet_062_p3 _ _ _) (steps_seq trans (meet_062_p4 _ _ _) (steps_seq trans (cross_l trans meet_062_p5 (v3 + 2) _ _) (steps_seq trans (meet_062_p6 _ _ _) (steps_seq trans (meet_062_p7 _ _ _) (steps_seq trans (cross_l trans meet_062_p5 (v2) _ _) (steps_seq trans (meet_062_p8 _ _ _) (steps_seq trans (cross_l trans meet_062_p5 (v1 + 1) _ _) (meet_062_p9 _ _ _)))))))))))))

theorem meet_063_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_063_p1 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_063_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_063_p3 : ∀ v2 v3 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (rep (v3 + 2) [false, false] (R)))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (rep (v3 + 1) [false, false] (R))))))), .C⟩ := fun _ _ _ _ => rfl
theorem meet_063_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_063_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_063_p6 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_063_p7 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 63 (first used at step 39269): `L (00)^(v0+2) 0 (11)^(v1+2) 1  A>  1 (10)^(v2+4) 1^2 (00)^(v3+2) R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^4 1 (01)^(v2+2) 1 0^2 1^2 (00)^(v3+1) R`, the next left turn. -/
theorem meet_063 (v0 v1 v2 v3 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 32) ⟨cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L)))), cons true (rep (v2 + 4) [true, false] (cons true (cons true (rep (v3 + 2) [false, false] (R))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (rep (v3 + 1) [false, false] (R)))))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (6 + ((v1 + 1) * 2 + (3)))))))) = 2 * v1 + 4 * v2 + 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_063_p0 _ _ _) (steps_seq trans (meet_063_p1 _ _ _) (steps_seq trans (cross_r trans meet_063_p2 (v2 + 3) _ _) (steps_seq trans (meet_063_p3 _ _ _ _) (steps_seq trans (meet_063_p4 _ _ _) (steps_seq trans (cross_l trans meet_063_p5 (v2 + 2) _ _) (steps_seq trans (meet_063_p6 _ _ _) (steps_seq trans (cross_l trans meet_063_p5 (v1 + 1) _ _) (meet_063_p7 _ _ _))))))))))

theorem meet_064_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 30 ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))), .D⟩ := fun _ _ _ => rfl
theorem meet_064_p1 : ∀ v0 : Nat, ∀ L R : Tape, steps 2 ⟨rep (v0 + 1) [false, false] (L), cons false (R), .D⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (R))), .A⟩ := fun _ _ _ => rfl

/-- Rule 64 (first used at step 40611): `L (00)^(v0+2)  A>  0 1 0 1^2 (10)^3 1^2 0^2 R` reaches `L (00)^(v0)  A>  0 1 0^3 1^2 0^4 1 0 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_064 (v0 : Nat) (L R : Tape) :
    steps (32) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))))), .A⟩ := by
  have hn : 30 + (2) = 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_064_p0 _ _ _) (meet_064_p1 _ _ _)))

theorem meet_065_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 4) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 4) [true, false] (R)) = rep (v0 + 4) [false, true] (cons false (R)) from
    rep_rotate (v0 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_065_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_065_p2 : ∀ L R : Tape, steps 9 ⟨L, cons false (cons true (cons true (cons true (cons false (cons false (R)))))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 65 (first used at step 40698): `L 0^3  A>  0 (10)^(v0+4) 1^3 0^2 R` reaches `L 0^3 (11)^(v0+4) 1  A>  1^2 0 1^2 R`, the next left turn. -/
theorem meet_065 (v0 : Nat) (L R : Tape) :
    steps (2 * v0 + 17) ⟨cons false (cons false (cons false (L))), cons false (rep (v0 + 4) [true, false] (cons true (cons true (cons true (cons false (cons false (R))))))), .A⟩ = some ⟨cons true (rep (v0 + 4) [true, true] (cons false (cons false (cons false (L))))), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 0 + ((v0 + 4) * 2 + (9)) = 2 * v0 + 17 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_065_p0 _ _ _) (steps_seq trans (cross_r trans meet_065_p1 (v0 + 4) _ _) (meet_065_p2 _ _))))

theorem meet_066_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 27 ⟨cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L)))))), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨rep (v0 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_066_p1 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_066_p2 : ∀ L R : Tape, steps 3 ⟨cons false (cons false (cons false (L))), cons true (R), .C⟩ = some ⟨L, cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ => rfl

/-- Rule 66 (first used at step 40729): `L 0^3 (11)^(v0+2) 1 0^2 1^2  A>  0 1 0 1^3 0 1^2 0^2 R` reaches `L  A>  0 1 0 1 (01)^(v0+1) 1 0^4 1 0 1^2 0^3 1 0^2 1^2 R`, the next left turn. -/
theorem meet_066 (v0 : Nat) (L R : Tape) :
    steps (2 * v0 + 32) ⟨cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (cons false (cons false (cons false (L))))))))), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨L, cons false (cons true (cons false (cons true (rep (v0 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))))), .A⟩ := by
  have hn : 27 + ((v0 + 1) * 2 + (3)) = 2 * v0 + 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_066_p0 _ _ _) (steps_seq trans (cross_l trans meet_066_p1 (v0 + 1) _ _) (meet_066_p2 _ _))))

theorem meet_067_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 4) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 4) [true, false] (R)) = rep (v2 + 4) [false, true] (cons false (R)) from
    rep_rotate (v2 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_067_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_067_p2 : ∀ v2 v3 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 4) [true, true] (L), cons false (cons true (cons true (rep (v3 + 2) [false, false] (R)))), .A⟩ = some ⟨cons true (rep (v2 + 3) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (rep (v3 + 1) [false, false] (R))))))), .C⟩ := fun _ _ _ _ => rfl
theorem meet_067_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 3) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 3) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 3) [true, true] (L)) = rep (v2 + 3) [true, true] (cons true (L)) from
    rep_rotate (v2 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_067_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_067_p5 : ∀ v1 : Nat, ∀ L R : Tape, steps 8 ⟨cons true (cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (R))))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_067_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 67 (first used at step 40767): `L (00)^(v0+2) 0 (11)^(v1+2) 1 0^2 1^2  A>  0 (10)^(v2+4) 1^2 (00)^(v3+2) R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^4 1 0 1 (01)^(v2+3) 1 0^2 1^2 (00)^(v3+1) R`, the next left turn. -/
theorem meet_067 (v0 v1 v2 v3 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 36) ⟨cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L)))))))), cons false (rep (v2 + 4) [true, false] (cons true (cons true (rep (v3 + 2) [false, false] (R))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (rep (v2 + 3) [false, true] (cons true (cons false (cons false (cons true (cons true (rep (v3 + 1) [false, false] (R)))))))))))))))))))), .A⟩ := by
  have hn : 0 + ((v2 + 4) * 2 + (9 + (0 + ((v2 + 3) * 2 + (8 + ((v1 + 1) * 2 + (3))))))) = 2 * v1 + 4 * v2 + 36 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_067_p0 _ _ _) (steps_seq trans (cross_r trans meet_067_p1 (v2 + 4) _ _) (steps_seq trans (meet_067_p2 _ _ _ _) (steps_seq trans (meet_067_p3 _ _ _) (steps_seq trans (cross_l trans meet_067_p4 (v2 + 3) _ _) (steps_seq trans (meet_067_p5 _ _ _) (steps_seq trans (cross_l trans meet_067_p4 (v1 + 1) _ _) (meet_067_p6 _ _ _)))))))))

theorem meet_068_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_068_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_068_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_068_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 3 ⟨L, cons false (cons true (rep (v2 + 4) [true, false] (R))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_068_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_068_p5 : ∀ v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_068_p6 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_068_p7 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_068_p8 : ∀ L R : Tape, steps 3 ⟨cons true (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons false (cons false (cons true (R)))), .D⟩ := fun _ _ => rfl
theorem meet_068_p9 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 3) [true, true] (L)), R, .D⟩ = some ⟨rep (v1 + 3) [true, true] (cons true (L)), R, .D⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 3) [true, true] (L)) = rep (v1 + 3) [true, true] (cons true (L)) from
    rep_rotate (v1 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_068_p10 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_068_p11 : ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (cons true (L)))), cons true (R), .D⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 68 (first used at step 334830): `L (11)^(v0+2) 1  A>  1 (10)^(v1+4) 1 (10)^(v2+4) 1^2 0^2 R` reaches `L (11)^(v0+2)  A>  1 (10)^2 (10)^(v1+3) 0^2 1 (01)^(v2+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_068 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (4 * v1 + 4 * v2 + 43) ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (rep (v1 + 4) [true, false] (cons true (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨rep (v0 + 2) [true, true] (L), cons true (cons true (cons false (cons true (cons false (rep (v1 + 3) [true, false] (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (3 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (3 + (0 + ((v1 + 3) * 2 + (4)))))))))))) = 4 * v1 + 4 * v2 + 43 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_068_p0 _ _ _) (steps_seq trans (meet_068_p1 _ _ _) (steps_seq trans (cross_r trans meet_068_p2 (v1 + 3) _ _) (steps_seq trans (meet_068_p3 _ _ _) (steps_seq trans (meet_068_p4 _ _ _) (steps_seq trans (cross_r trans meet_068_p2 (v2 + 3) _ _) (steps_seq trans (meet_068_p5 _ _ _) (steps_seq trans (meet_068_p6 _ _ _) (steps_seq trans (cross_l trans meet_068_p7 (v2 + 2) _ _) (steps_seq trans (meet_068_p8 _ _) (steps_seq trans (meet_068_p9 _ _ _) (steps_seq trans (cross_l trans meet_068_p10 (v1 + 3) _ _) (meet_068_p11 _ _))))))))))))))

theorem meet_069_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_069_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_069_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_069_p3 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_069_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_069_p5 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [false, false] (L))), cons true (R), .C⟩ = some ⟨cons false (rep (v0 + 1) [false, false] (L)), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 69 (first used at step 335433): `L (00)^(v0+2)  A>  1 (10)^(v1+4) 0^2 R` reaches `L (00)^(v0+1) 0  A>  0 1 0 1 (01)^(v1+3) 1 0 R`, the next left turn. -/
theorem meet_069 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 19) ⟨rep (v0 + 2) [false, false] (L), cons true (rep (v1 + 4) [true, false] (cons false (cons false (R)))), .A⟩ = some ⟨cons false (rep (v0 + 1) [false, false] (L)), cons false (cons true (cons false (cons true (rep (v1 + 3) [false, true] (cons true (cons false (R))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (2 + ((v1 + 3) * 2 + (3))))) = 4 * v1 + 19 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_069_p0 _ _ _) (steps_seq trans (meet_069_p1 _ _ _) (steps_seq trans (cross_r trans meet_069_p2 (v1 + 3) _ _) (steps_seq trans (meet_069_p3 _ _) (steps_seq trans (cross_l trans meet_069_p4 (v1 + 3) _ _) (meet_069_p5 _ _ _)))))))

theorem meet_070_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 1 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons true (L), rep (v1 + 4) [true, false] (R), .B⟩ := fun _ _ _ => rfl
theorem meet_070_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .B⟩ = some ⟨app [] (app [true, true] L), R, .B⟩ := fun _ _ => rfl
theorem meet_070_p2 : ∀ v2 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v2 + 4) [true, false] (R)), .B⟩ = some ⟨cons false (cons true (L)), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_070_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_070_p4 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_070_p5 : ∀ v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_070_p6 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_070_p7 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_070_p8 : ∀ L R : Tape, steps 3 ⟨cons true (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons false (cons false (cons true (R)))), .D⟩ := fun _ _ => rfl
theorem meet_070_p9 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_070_p10 : ∀ v0 : Nat, ∀ L R : Tape, steps 4 ⟨cons true (cons false (rep (v0 + 2) [false, false] (L))), cons true (R), .D⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 70 (first used at step 335508): `L (00)^(v0+2) 0  A>  0 (10)^(v1+4) 1 (10)^(v2+4) 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 (10)^2 (10)^(v1+4) 0^2 1 (01)^(v2+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_070 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (4 * v1 + 4 * v2 + 45) ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (rep (v1 + 4) [true, false] (cons true (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (rep (v1 + 4) [true, false] (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R))))))))))))))), .A⟩ := by
  have hn : 1 + ((v1 + 4) * 2 + (2 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (3 + ((v1 + 4) * 2 + (4)))))))))) = 4 * v1 + 4 * v2 + 45 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_070_p0 _ _ _) (steps_seq trans (cross_r trans meet_070_p1 (v1 + 4) _ _) (steps_seq trans (meet_070_p2 _ _ _) (steps_seq trans (meet_070_p3 _ _ _) (steps_seq trans (cross_r trans meet_070_p4 (v2 + 3) _ _) (steps_seq trans (meet_070_p5 _ _ _) (steps_seq trans (meet_070_p6 _ _ _) (steps_seq trans (cross_l trans meet_070_p7 (v2 + 2) _ _) (steps_seq trans (meet_070_p8 _ _) (steps_seq trans (cross_l trans meet_070_p9 (v1 + 4) _ _) (meet_070_p10 _ _ _))))))))))))

theorem meet_071_p0 : ∀ L R : Tape, steps 30 ⟨cons true (cons true (L)), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))))), .A⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))), .D⟩ := fun _ _ => rfl
theorem meet_071_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 5 ⟨cons false (cons false (cons true (rep (v1 + 2) [true, true] (L)))), cons true (R), .D⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_071_p2 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_071_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 71 (first used at step 343267): `L (00)^(v0+2) 0 (11)^(v1+2) 1 0^2 1^2  A>  0 1 0 1^2 (10)^3 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^4 1 0 1^2 0^4 1 0 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_071 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 40) ⟨cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L)))))))), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))))))))), .A⟩ := by
  have hn : 30 + (5 + ((v1 + 1) * 2 + (3))) = 2 * v1 + 40 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_071_p0 _ _) (steps_seq trans (meet_071_p1 _ _ _) (steps_seq trans (cross_l trans meet_071_p2 (v1 + 1) _ _) (meet_071_p3 _ _ _)))))

theorem meet_072_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 4) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 4) [true, false] (R)) = rep (v0 + 4) [false, true] (cons false (R)) from
    rep_rotate (v0 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_072_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_072_p2 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_072_p3 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_072_p4 : ∀ L R : Tape, steps 3 ⟨cons false (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ => rfl

/-- Rule 72 (first used at step 343795): `L 1^2 0^2  A>  0 (10)^(v0+4) 0 R` reaches `L 1  A>  1^2 0 1 (01)^(v0+4) 1 R`, the next left turn. -/
theorem meet_072 (v0 : Nat) (L R : Tape) :
    steps (4 * v0 + 21) ⟨cons false (cons false (cons true (cons true (L)))), cons false (rep (v0 + 4) [true, false] (cons false (R))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons true (rep (v0 + 4) [false, true] (cons true (R)))))), .A⟩ := by
  have hn : 0 + ((v0 + 4) * 2 + (2 + ((v0 + 4) * 2 + (3)))) = 4 * v0 + 21 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_072_p0 _ _ _) (steps_seq trans (cross_r trans meet_072_p1 (v0 + 4) _ _) (steps_seq trans (meet_072_p2 _ _) (steps_seq trans (cross_l trans meet_072_p3 (v0 + 4) _ _) (meet_072_p4 _ _))))))

theorem meet_073_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v0 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_073_p1 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 3) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 3) [true, false] (R)) = rep (v0 + 3) [false, true] (cons false (R)) from
    rep_rotate (v0 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_073_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_073_p3 : ∀ L R : Tape, steps 9 ⟨L, cons false (cons true (cons true (cons true (cons false (cons false (R)))))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 73 (first used at step 343864): `L 1  A>  1 (10)^(v0+4) 1^3 0^2 R` reaches `L 1 0^2 (11)^(v0+3) 1  A>  1^2 0 1^2 R`, the next left turn. -/
theorem meet_073 (v0 : Nat) (L R : Tape) :
    steps (2 * v0 + 17) ⟨cons true (L), cons true (rep (v0 + 4) [true, false] (cons true (cons true (cons true (cons false (cons false (R))))))), .A⟩ = some ⟨cons true (rep (v0 + 3) [true, true] (cons false (cons false (cons true (L))))), cons true (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 2 + (0 + ((v0 + 3) * 2 + (9))) = 2 * v0 + 17 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_073_p0 _ _ _) (steps_seq trans (meet_073_p1 _ _ _) (steps_seq trans (cross_r trans meet_073_p2 (v0 + 3) _ _) (meet_073_p3 _ _)))))

theorem meet_074_p0 : ∀ L R : Tape, steps 19 ⟨L, cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R)))))))))), .C⟩ := fun _ _ => rfl
theorem meet_074_p1 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_074_p2 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_074_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_074_p4 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 74 (first used at step 344061): `L (11)^(v0+2) 0^2 (11)^(v1+2) 1 0^2 (11)^(v2+2)  A>  0 1 0 1^3 0 1^2 0^2 R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+1) 1 0^4 1 (01)^(v2+2) 1 0^3 1 0^2 1^2 R`, the next left turn. -/
theorem meet_074 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 2 * v2 + 34) ⟨rep (v2 + 2) [true, true] (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (L)))))))), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))))))), .A⟩ := by
  have hn : 19 + (0 + ((v2 + 2) * 2 + (6 + ((v1 + 1) * 2 + (3))))) = 2 * v1 + 2 * v2 + 34 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_074_p0 _ _) (steps_seq trans (meet_074_p1 _ _ _) (steps_seq trans (cross_l trans meet_074_p2 (v2 + 2) _ _) (steps_seq trans (meet_074_p3 _ _ _) (steps_seq trans (cross_l trans meet_074_p2 (v1 + 1) _ _) (meet_074_p4 _ _ _)))))))

theorem meet_075_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_075_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_075_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_075_p3 : ∀ v1 v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 3) [true, true] (L), cons false (cons true (cons true (rep (v2 + 2) [false, false] (R)))), .A⟩ = some ⟨cons true (rep (v1 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R))))))), .C⟩ := fun _ _ _ _ => rfl
theorem meet_075_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_075_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_075_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_075_p7 : ∀ L R : Tape, steps 3 ⟨cons false (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ => rfl

/-- Rule 75 (first used at step 344105): `L 1 0^2 (11)^(v0+2) 1  A>  1 (10)^(v1+4) 1^2 (00)^(v2+2) R` reaches `L  A>  1^2 0 1 (01)^(v0+1) 1 0^4 1 (01)^(v1+2) 1 0^2 1^2 (00)^(v2+1) R`, the next left turn. -/
theorem meet_075 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v0 + 4 * v1 + 32) ⟨cons true (rep (v0 + 2) [true, true] (cons false (cons false (cons true (L))))), cons true (rep (v1 + 4) [true, false] (cons true (cons true (rep (v2 + 2) [false, false] (R))))), .A⟩ = some ⟨L, cons true (cons true (cons false (cons true (rep (v0 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v1 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R)))))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (9 + (0 + ((v1 + 2) * 2 + (6 + ((v0 + 1) * 2 + (3)))))))) = 2 * v0 + 4 * v1 + 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_075_p0 _ _ _) (steps_seq trans (meet_075_p1 _ _ _) (steps_seq trans (cross_r trans meet_075_p2 (v1 + 3) _ _) (steps_seq trans (meet_075_p3 _ _ _ _) (steps_seq trans (meet_075_p4 _ _ _) (steps_seq trans (cross_l trans meet_075_p5 (v1 + 2) _ _) (steps_seq trans (meet_075_p6 _ _ _) (steps_seq trans (cross_l trans meet_075_p5 (v0 + 1) _ _) (meet_075_p7 _ _))))))))))

theorem meet_076_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v0 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_076_p1 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 3) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 3) [true, false] (R)) = rep (v0 + 3) [false, true] (cons false (R)) from
    rep_rotate (v0 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_076_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_076_p3 : ∀ v0 v1 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v0 + 3) [true, true] (L), cons false (cons true (cons true (rep (v1 + 2) [false, false] (R)))), .A⟩ = some ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (rep (v1 + 1) [false, false] (R))))))), .C⟩ := fun _ _ _ _ => rfl
theorem meet_076_p4 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v0 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v0 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v0 L R => by
  simp only [steps_zero, show cons true (rep (v0 + 2) [true, true] (L)) = rep (v0 + 2) [true, true] (cons true (L)) from
    rep_rotate (v0 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_076_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_076_p6 : ∀ L R : Tape, steps 5 ⟨cons true (cons false (cons false (cons false (cons false (L))))), cons true (R), .C⟩ = some ⟨L, cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .A⟩ := fun _ _ => rfl

/-- Rule 76 (first used at step 344167): `L 0^2  A>  1 (10)^(v0+4) 1^2 (00)^(v1+2) R` reaches `L  A>  0 1 0^3 1 (01)^(v0+2) 1 0^2 1^2 (00)^(v1+1) R`, the next left turn. -/
theorem meet_076 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v0 + 26) ⟨cons false (cons false (L)), cons true (rep (v0 + 4) [true, false] (cons true (cons true (rep (v1 + 2) [false, false] (R))))), .A⟩ = some ⟨L, cons false (cons true (cons false (cons false (cons false (cons true (rep (v0 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (rep (v1 + 1) [false, false] (R))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v0 + 3) * 2 + (9 + (0 + ((v0 + 2) * 2 + (5)))))) = 4 * v0 + 26 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_076_p0 _ _ _) (steps_seq trans (meet_076_p1 _ _ _) (steps_seq trans (cross_r trans meet_076_p2 (v0 + 3) _ _) (steps_seq trans (meet_076_p3 _ _ _ _) (steps_seq trans (meet_076_p4 _ _ _) (steps_seq trans (cross_l trans meet_076_p5 (v0 + 2) _ _) (meet_076_p6 _ _))))))))

theorem meet_077_p0 : ∀ L R : Tape, steps 6 ⟨L, cons false (cons true (cons false (cons false (R)))), .A⟩ = some ⟨L, cons true (cons false (cons true (cons true (R)))), .C⟩ := fun _ _ => rfl
theorem meet_077_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_077_p2 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_077_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 5 ⟨cons true (cons false (rep (v0 + 2) [false, false] (L))), cons true (R), .C⟩ = some ⟨cons false (rep (v0) [false, false] (L)), cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 77 (first used at step 344237): `L (00)^(v0+2) 0 (11)^(v1+2) 1  A>  0 1 0^3 R` reaches `L (00)^(v0) 0  A>  0 1 0^3 1 (01)^(v1+2) 0 1^2 0 R`, the next left turn. -/
theorem meet_077 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 15) ⟨cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L)))), cons false (cons true (cons false (cons false (cons false (R))))), .A⟩ = some ⟨cons false (rep (v0) [false, false] (L)), cons false (cons true (cons false (cons false (cons false (cons true (rep (v1 + 2) [false, true] (cons false (cons true (cons true (cons false (R))))))))))), .A⟩ := by
  have hn : 6 + (0 + ((v1 + 2) * 2 + (5))) = 2 * v1 + 15 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_077_p0 _ _) (steps_seq trans (meet_077_p1 _ _ _) (steps_seq trans (cross_l trans meet_077_p2 (v1 + 2) _ _) (meet_077_p3 _ _ _)))))

theorem meet_078_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 9 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (cons true (cons false (cons false (R)))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 78 (first used at step 344392): `L (00)^(v0+2) 0  A>  0 1 0^3 R` reaches `L (00)^(v0+1)  A>  0 (10)^2 1^2 0 R`, the next left turn. -/
theorem meet_078 (v0 : Nat) (L R : Tape) :
    steps (9) ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (cons true (cons false (cons false (cons false (R))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (R)))))))), .A⟩ := by
  have hn : 9 = 9 := by omega
  exact steps_congr trans hn ((meet_078_p0 _ _ _))

theorem meet_079_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 7 ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (rep (v1 + 4) [true, false] (R))))))), .A⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (L))))))), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_079_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_079_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_079_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 3 ⟨L, cons false (cons true (rep (v2 + 4) [true, false] (R))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_079_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_079_p5 : ∀ v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_079_p6 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_079_p7 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_079_p8 : ∀ L R : Tape, steps 3 ⟨cons true (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons false (cons false (cons true (R)))), .D⟩ := fun _ _ => rfl
theorem meet_079_p9 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 3) [true, true] (L)), R, .D⟩ = some ⟨rep (v1 + 3) [true, true] (cons true (L)), R, .D⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 3) [true, true] (L)) = rep (v1 + 3) [true, true] (cons true (L)) from
    rep_rotate (v1 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_079_p10 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_079_p11 : ∀ v0 : Nat, ∀ L R : Tape, steps 12 ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (rep (v0 + 2) [false, false] (L))))))))), cons true (R), .D⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons false (R))))))))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 79 (first used at step 344401): `L (00)^(v0+2)  A>  0 (10)^2 1 (10)^(v1+4) 1 (10)^(v2+4) 1^2 0^2 R` reaches `L (00)^(v0)  A>  0 1 0^3 1 0 1^2 0^2 1 0 (10)^(v1+3) 0^2 1 (01)^(v2+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_079 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (4 * v1 + 4 * v2 + 56) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (rep (v1 + 4) [true, false] (cons true (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons false (R))))))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons false (rep (v1 + 3) [true, false] (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))))))))), .A⟩ := by
  have hn : 7 + (0 + ((v1 + 3) * 2 + (3 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (3 + (0 + ((v1 + 3) * 2 + (12)))))))))))) = 4 * v1 + 4 * v2 + 56 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_079_p0 _ _ _) (steps_seq trans (meet_079_p1 _ _ _) (steps_seq trans (cross_r trans meet_079_p2 (v1 + 3) _ _) (steps_seq trans (meet_079_p3 _ _ _) (steps_seq trans (meet_079_p4 _ _ _) (steps_seq trans (cross_r trans meet_079_p2 (v2 + 3) _ _) (steps_seq trans (meet_079_p5 _ _ _) (steps_seq trans (meet_079_p6 _ _ _) (steps_seq trans (cross_l trans meet_079_p7 (v2 + 2) _ _) (steps_seq trans (meet_079_p8 _ _) (steps_seq trans (meet_079_p9 _ _ _) (steps_seq trans (cross_l trans meet_079_p10 (v1 + 3) _ _) (meet_079_p11 _ _ _))))))))))))))

theorem meet_080_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 29 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 80 (first used at step 344786): `L (00)^(v0+2) 0  A>  0 (10)^2 1 (10)^2 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 (10)^4 0^2 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_080 (v0 : Nat) (L R : Tape) :
    steps (29) ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))), .A⟩ := by
  have hn : 29 = 29 := by omega
  exact steps_congr trans hn ((meet_080_p0 _ _ _))

theorem meet_081_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨L, cons true (cons true (cons false (rep (v1 + 2) [true, true] (R)))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (L)))), cons true (rep (v1 + 1) [true, true] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_081_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons true (rep (v1 + 1) [true, true] (R)), .A⟩ = some ⟨L, rep (v1 + 1) [true, true] (cons true (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 1) [true, true] (R)) = rep (v1 + 1) [true, true] (cons true (R)) from
    rep_rotate (v1 + 1) [true] [true, true] [true, true] rfl (R)]
theorem meet_081_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_081_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_081_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_081_p5 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_081_p6 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_081_p7 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_081_p8 : ∀ v1 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v1 + 1) [false, false] (L))), cons true (R), .C⟩ = some ⟨cons false (rep (v1) [false, false] (L)), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 81 (first used at step 344931): `L (11)^(v0+2) 1  A>  1^2 0 (11)^(v1+2) (10)^(v2+4) 0^2 R` reaches `L (11)^(v0+2) 1 0^2 1^2 (00)^(v1) 0  A>  0 1 0 1 (01)^(v2+3) 1 0 R`, the next left turn. -/
theorem meet_081 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 25) ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (cons true (cons false (rep (v1 + 2) [true, true] (rep (v2 + 4) [true, false] (cons false (cons false (R))))))), .A⟩ = some ⟨cons false (rep (v1) [false, false] (cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L)))))))), cons false (cons true (cons false (cons true (rep (v2 + 3) [false, true] (cons true (cons false (R))))))), .A⟩ := by
  have hn : 4 + (0 + ((v1 + 1) * 2 + (2 + (0 + ((v2 + 3) * 2 + (2 + ((v2 + 3) * 2 + (3)))))))) = 2 * v1 + 4 * v2 + 25 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_081_p0 _ _ _) (steps_seq trans (meet_081_p1 _ _ _) (steps_seq trans (cross_r trans meet_081_p2 (v1 + 1) _ _) (steps_seq trans (meet_081_p3 _ _ _) (steps_seq trans (meet_081_p4 _ _ _) (steps_seq trans (cross_r trans meet_081_p5 (v2 + 3) _ _) (steps_seq trans (meet_081_p6 _ _) (steps_seq trans (cross_l trans meet_081_p7 (v2 + 3) _ _) (meet_081_p8 _ _ _))))))))))

theorem meet_082_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 4) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 4) [true, false] (R)) = rep (v0 + 4) [false, true] (cons false (R)) from
    rep_rotate (v0 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_082_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_082_p2 : ∀ v1 : Nat, ∀ L R : Tape, steps 3 ⟨L, cons false (cons true (rep (v1 + 4) [true, false] (R))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_082_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_082_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v1 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_082_p5 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_082_p6 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_082_p7 : ∀ L R : Tape, steps 3 ⟨cons true (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons false (cons false (cons true (R)))), .D⟩ := fun _ _ => rfl
theorem meet_082_p8 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v0 + 4) [true, true] (L)), R, .D⟩ = some ⟨rep (v0 + 4) [true, true] (cons true (L)), R, .D⟩ := fun v0 L R => by
  simp only [steps_zero, show cons true (rep (v0 + 4) [true, true] (L)) = rep (v0 + 4) [true, true] (cons true (L)) from
    rep_rotate (v0 + 4) [true] [true, true] [true, true] rfl (L)]
theorem meet_082_p9 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_082_p10 : ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (cons false (L)))), cons true (R), .D⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 82 (first used at step 345238): `L 0^3  A>  0 (10)^(v0+4) 1 (10)^(v1+4) 1^2 0^2 R` reaches `L  A>  0 (10)^2 (10)^(v0+4) 0^2 1 (01)^(v1+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_082 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v0 + 4 * v1 + 45) ⟨cons false (cons false (cons false (L))), cons false (rep (v0 + 4) [true, false] (cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (rep (v0 + 4) [true, false] (cons false (cons false (cons true (rep (v1 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R))))))))))))))), .A⟩ := by
  have hn : 0 + ((v0 + 4) * 2 + (3 + (0 + ((v1 + 3) * 2 + (9 + (0 + ((v1 + 2) * 2 + (3 + (0 + ((v0 + 4) * 2 + (4))))))))))) = 4 * v0 + 4 * v1 + 45 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_082_p0 _ _ _) (steps_seq trans (cross_r trans meet_082_p1 (v0 + 4) _ _) (steps_seq trans (meet_082_p2 _ _ _) (steps_seq trans (meet_082_p3 _ _ _) (steps_seq trans (cross_r trans meet_082_p1 (v1 + 3) _ _) (steps_seq trans (meet_082_p4 _ _ _) (steps_seq trans (meet_082_p5 _ _ _) (steps_seq trans (cross_l trans meet_082_p6 (v1 + 2) _ _) (steps_seq trans (meet_082_p7 _ _) (steps_seq trans (meet_082_p8 _ _ _) (steps_seq trans (cross_l trans meet_082_p9 (v0 + 4) _ _) (meet_082_p10 _ _)))))))))))))

theorem meet_083_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 4) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 4) [true, false] (R)) = rep (v1 + 4) [false, true] (cons false (R)) from
    rep_rotate (v1 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_083_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_083_p2 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_083_p3 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_083_p4 : ∀ L R : Tape, steps 5 ⟨cons true (cons true (cons false (cons false (cons true (L))))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (cons true (R)))))), .A⟩ := fun _ _ => rfl

/-- Rule 83 (first used at step 345599): `L (11)^(v0+2) 1 0^2 1^2  A>  0 (10)^(v1+4) 0^2 R` reaches `L (11)^(v0+2)  A>  1 (10)^2 1 (01)^(v1+4) 1 0 R`, the next left turn. -/
theorem meet_083 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 23) ⟨cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L)))))), cons false (rep (v1 + 4) [true, false] (cons false (cons false (R)))), .A⟩ = some ⟨rep (v0 + 2) [true, true] (L), cons true (cons true (cons false (cons true (cons false (cons true (rep (v1 + 4) [false, true] (cons true (cons false (R))))))))), .A⟩ := by
  have hn : 0 + ((v1 + 4) * 2 + (2 + ((v1 + 4) * 2 + (5)))) = 4 * v1 + 23 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_083_p0 _ _ _) (steps_seq trans (cross_r trans meet_083_p1 (v1 + 4) _ _) (steps_seq trans (meet_083_p2 _ _) (steps_seq trans (cross_l trans meet_083_p3 (v1 + 4) _ _) (meet_083_p4 _ _))))))

theorem meet_084_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_084_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_084_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_084_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 3 ⟨L, cons false (cons true (rep (v2 + 4) [true, false] (R))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_084_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_084_p5 : ∀ v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_084_p6 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_084_p7 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_084_p8 : ∀ L R : Tape, steps 3 ⟨cons true (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons false (cons false (cons true (R)))), .D⟩ := fun _ _ => rfl
theorem meet_084_p9 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 3) [true, true] (L)), R, .D⟩ = some ⟨rep (v1 + 3) [true, true] (cons true (L)), R, .D⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 3) [true, true] (L)) = rep (v1 + 3) [true, true] (cons true (L)) from
    rep_rotate (v1 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_084_p10 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_084_p11 : ∀ v0 : Nat, ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (rep (v0 + 2) [true, true] (L)))), cons true (R), .D⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 84 (first used at step 345910): `L (11)^(v0+2)  A>  1 (10)^(v1+4) 1 (10)^(v2+4) 1^2 0^2 R` reaches `L (11)^(v0+1) 1  A>  1 (10)^2 (10)^(v1+3) 0^2 1 (01)^(v2+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_084 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (4 * v1 + 4 * v2 + 43) ⟨rep (v0 + 2) [true, true] (L), cons true (rep (v1 + 4) [true, false] (cons true (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (rep (v1 + 3) [true, false] (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (3 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (3 + (0 + ((v1 + 3) * 2 + (4)))))))))))) = 4 * v1 + 4 * v2 + 43 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_084_p0 _ _ _) (steps_seq trans (meet_084_p1 _ _ _) (steps_seq trans (cross_r trans meet_084_p2 (v1 + 3) _ _) (steps_seq trans (meet_084_p3 _ _ _) (steps_seq trans (meet_084_p4 _ _ _) (steps_seq trans (cross_r trans meet_084_p2 (v2 + 3) _ _) (steps_seq trans (meet_084_p5 _ _ _) (steps_seq trans (meet_084_p6 _ _ _) (steps_seq trans (cross_l trans meet_084_p7 (v2 + 2) _ _) (steps_seq trans (meet_084_p8 _ _) (steps_seq trans (meet_084_p9 _ _ _) (steps_seq trans (cross_l trans meet_084_p10 (v1 + 3) _ _) (meet_084_p11 _ _ _))))))))))))))

theorem meet_085_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 27 ⟨cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L)))))), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_085_p1 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_085_p2 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 85 (first used at step 354913): `L (00)^(v0+2) 0 (11)^(v1+2) 1 0^2 1^2  A>  0 1 0 1^3 0 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^4 1 0 1^2 0^3 1 0^2 1^2 R`, the next left turn. -/
theorem meet_085 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 32) ⟨cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L)))))))), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))))), .A⟩ := by
  have hn : 27 + ((v1 + 1) * 2 + (3)) = 2 * v1 + 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_085_p0 _ _ _) (steps_seq trans (cross_l trans meet_085_p1 (v1 + 1) _ _) (meet_085_p2 _ _ _))))

theorem meet_086_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 4) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 4) [true, false] (R)) = rep (v0 + 4) [false, true] (cons false (R)) from
    rep_rotate (v0 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_086_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_086_p2 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_086_p3 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_086_p4 : ∀ L R : Tape, steps 3 ⟨cons false (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ => rfl

/-- Rule 86 (first used at step 355033): `L 1^2 0^2  A>  0 (10)^(v0+4) 0^2 R` reaches `L 1  A>  1^2 0 1 (01)^(v0+4) 1 0 R`, the next left turn. -/
theorem meet_086 (v0 : Nat) (L R : Tape) :
    steps (4 * v0 + 21) ⟨cons false (cons false (cons true (cons true (L)))), cons false (rep (v0 + 4) [true, false] (cons false (cons false (R)))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons true (rep (v0 + 4) [false, true] (cons true (cons false (R))))))), .A⟩ := by
  have hn : 0 + ((v0 + 4) * 2 + (2 + ((v0 + 4) * 2 + (3)))) = 4 * v0 + 21 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_086_p0 _ _ _) (steps_seq trans (cross_r trans meet_086_p1 (v0 + 4) _ _) (steps_seq trans (meet_086_p2 _ _) (steps_seq trans (cross_l trans meet_086_p3 (v0 + 4) _ _) (meet_086_p4 _ _))))))

theorem meet_087_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v0 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_087_p1 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 3) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 3) [true, false] (R)) = rep (v0 + 3) [false, true] (cons false (R)) from
    rep_rotate (v0 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_087_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_087_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 3 ⟨L, cons false (cons true (rep (v1 + 4) [true, false] (R))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_087_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_087_p5 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v1 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_087_p6 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_087_p7 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_087_p8 : ∀ L R : Tape, steps 3 ⟨cons true (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons false (cons false (cons true (R)))), .D⟩ := fun _ _ => rfl
theorem meet_087_p9 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v0 + 3) [true, true] (L)), R, .D⟩ = some ⟨rep (v0 + 3) [true, true] (cons true (L)), R, .D⟩ := fun v0 L R => by
  simp only [steps_zero, show cons true (rep (v0 + 3) [true, true] (L)) = rep (v0 + 3) [true, true] (cons true (L)) from
    rep_rotate (v0 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_087_p10 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_087_p11 : ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (cons true (L)))), cons true (R), .D⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 87 (first used at step 355054): `L 1  A>  1 (10)^(v0+4) 1 (10)^(v1+4) 1^2 0^2 R` reaches `L  A>  1 (10)^2 (10)^(v0+3) 0^2 1 (01)^(v1+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_087 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v0 + 4 * v1 + 43) ⟨cons true (L), cons true (rep (v0 + 4) [true, false] (cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (rep (v0 + 3) [true, false] (cons false (cons false (cons true (rep (v1 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v0 + 3) * 2 + (3 + (0 + ((v1 + 3) * 2 + (9 + (0 + ((v1 + 2) * 2 + (3 + (0 + ((v0 + 3) * 2 + (4)))))))))))) = 4 * v0 + 4 * v1 + 43 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_087_p0 _ _ _) (steps_seq trans (meet_087_p1 _ _ _) (steps_seq trans (cross_r trans meet_087_p2 (v0 + 3) _ _) (steps_seq trans (meet_087_p3 _ _ _) (steps_seq trans (meet_087_p4 _ _ _) (steps_seq trans (cross_r trans meet_087_p2 (v1 + 3) _ _) (steps_seq trans (meet_087_p5 _ _ _) (steps_seq trans (meet_087_p6 _ _ _) (steps_seq trans (cross_l trans meet_087_p7 (v1 + 2) _ _) (steps_seq trans (meet_087_p8 _ _) (steps_seq trans (meet_087_p9 _ _ _) (steps_seq trans (cross_l trans meet_087_p10 (v0 + 3) _ _) (meet_087_p11 _ _))))))))))))))

theorem meet_088_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v0 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_088_p1 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 3) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 3) [true, false] (R)) = rep (v0 + 3) [false, true] (cons false (R)) from
    rep_rotate (v0 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_088_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_088_p3 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_088_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_088_p5 : ∀ L R : Tape, steps 3 ⟨cons false (cons false (cons false (L))), cons true (R), .C⟩ = some ⟨L, cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ => rfl

/-- Rule 88 (first used at step 355101): `L 0^2  A>  1 (10)^(v0+4) 0^2 R` reaches `L 0  A>  0 1 0 1 (01)^(v0+3) 1 0 R`, the next left turn. -/
theorem meet_088 (v0 : Nat) (L R : Tape) :
    steps (4 * v0 + 19) ⟨cons false (cons false (L)), cons true (rep (v0 + 4) [true, false] (cons false (cons false (R)))), .A⟩ = some ⟨cons false (L), cons false (cons true (cons false (cons true (rep (v0 + 3) [false, true] (cons true (cons false (R))))))), .A⟩ := by
  have hn : 2 + (0 + ((v0 + 3) * 2 + (2 + ((v0 + 3) * 2 + (3))))) = 4 * v0 + 19 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_088_p0 _ _ _) (steps_seq trans (meet_088_p1 _ _ _) (steps_seq trans (cross_r trans meet_088_p2 (v0 + 3) _ _) (steps_seq trans (meet_088_p3 _ _) (steps_seq trans (cross_l trans meet_088_p4 (v0 + 3) _ _) (meet_088_p5 _ _)))))))

theorem meet_089_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 4) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 4) [true, false] (R)) = rep (v2 + 4) [false, true] (cons false (R)) from
    rep_rotate (v2 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_089_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_089_p2 : ∀ L R : Tape, steps 21 ⟨L, cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))), .A⟩ = some ⟨cons true (L), cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))), .D⟩ := fun _ _ => rfl
theorem meet_089_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 4) [true, true] (L)), R, .D⟩ = some ⟨rep (v2 + 4) [true, true] (cons true (L)), R, .D⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 4) [true, true] (L)) = rep (v2 + 4) [true, true] (cons true (L)) from
    rep_rotate (v2 + 4) [true] [true, true] [true, true] rfl (L)]
theorem meet_089_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_089_p5 : ∀ v1 : Nat, ∀ L R : Tape, steps 5 ⟨cons true (cons false (cons true (rep (v1 + 2) [true, true] (L)))), cons true (R), .D⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons true (cons false (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_089_p6 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_089_p7 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 89 (first used at step 355128): `L (00)^(v0+2) 0 (11)^(v1+2) 1 0  A>  0 (10)^(v2+4) 1 (10)^3 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^2 1 0 (10)^(v2+4) 0^2 1 0 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_089 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 47) ⟨cons false (cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L))))), cons false (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons true (cons false (rep (v2 + 4) [true, false] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))))))), .A⟩ := by
  have hn : 0 + ((v2 + 4) * 2 + (21 + (0 + ((v2 + 4) * 2 + (5 + ((v1 + 1) * 2 + (3))))))) = 2 * v1 + 4 * v2 + 47 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_089_p0 _ _ _) (steps_seq trans (cross_r trans meet_089_p1 (v2 + 4) _ _) (steps_seq trans (meet_089_p2 _ _) (steps_seq trans (meet_089_p3 _ _ _) (steps_seq trans (cross_l trans meet_089_p4 (v2 + 4) _ _) (steps_seq trans (meet_089_p5 _ _ _) (steps_seq trans (cross_l trans meet_089_p6 (v1 + 1) _ _) (meet_089_p7 _ _ _)))))))))

theorem meet_090_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 4) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 4) [true, false] (R)) = rep (v1 + 4) [false, true] (cons false (R)) from
    rep_rotate (v1 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_090_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_090_p2 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 4) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v1 + 3) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_090_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 3) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 3) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 3) [true, true] (L)) = rep (v1 + 3) [true, true] (cons true (L)) from
    rep_rotate (v1 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_090_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_090_p5 : ∀ v0 : Nat, ∀ L R : Tape, steps 5 ⟨cons true (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 90 (first used at step 355373): `L (00)^(v0+2)  A>  0 (10)^(v1+4) 1^2 0^2 R` reaches `L (00)^(v0)  A>  0 1 0^3 1 (01)^(v1+3) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_090 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 28) ⟨rep (v0 + 2) [false, false] (L), cons false (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (rep (v1 + 3) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))), .A⟩ := by
  have hn : 0 + ((v1 + 4) * 2 + (9 + (0 + ((v1 + 3) * 2 + (5))))) = 4 * v1 + 28 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_090_p0 _ _ _) (steps_seq trans (cross_r trans meet_090_p1 (v1 + 4) _ _) (steps_seq trans (meet_090_p2 _ _ _) (steps_seq trans (meet_090_p3 _ _ _) (steps_seq trans (cross_l trans meet_090_p4 (v1 + 3) _ _) (meet_090_p5 _ _ _)))))))

theorem meet_091_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 4) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 4) [true, false] (R)) = rep (v1 + 4) [false, true] (cons false (R)) from
    rep_rotate (v1 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_091_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_091_p2 : ∀ v2 : Nat, ∀ L R : Tape, steps 3 ⟨L, cons false (cons true (rep (v2 + 4) [true, false] (R))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_091_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_091_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_091_p5 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_091_p6 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_091_p7 : ∀ L R : Tape, steps 3 ⟨cons true (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons false (cons false (cons true (R)))), .D⟩ := fun _ _ => rfl
theorem meet_091_p8 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 4) [true, true] (L)), R, .D⟩ = some ⟨rep (v1 + 4) [true, true] (cons true (L)), R, .D⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 4) [true, true] (L)) = rep (v1 + 4) [true, true] (cons true (L)) from
    rep_rotate (v1 + 4) [true] [true, true] [true, true] rfl (L)]
theorem meet_091_p9 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_091_p10 : ∀ v0 : Nat, ∀ L R : Tape, steps 5 ⟨cons true (cons false (cons true (rep (v0 + 2) [true, true] (L)))), cons true (R), .D⟩ = some ⟨rep (v0 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons true (cons false (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_091_p11 : ∀ R : Tape, steps 3 ⟨blank, cons true (R), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ => rfl

/-- Rule 91 (first used at step 369004): `0^inf (11)^(v0+2) 1 0  A>  0 (10)^(v1+4) 1 (10)^(v2+4) 1^2 0^2 R` reaches `0^inf  A>  0 1 0 1 (01)^(v0+1) 1 0^2 1 0 (10)^(v1+4) 0^2 1 (01)^(v2+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_091 (v0 v1 v2 : Nat) (R : Tape) :
    steps (2 * v0 + 4 * v1 + 4 * v2 + 51) ⟨cons false (cons true (rep (v0 + 2) [true, true] (blank))), cons false (rep (v1 + 4) [true, false] (cons true (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (rep (v0 + 1) [false, true] (cons true (cons false (cons false (cons true (cons false (rep (v1 + 4) [true, false] (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))), .A⟩ := by
  have hn : 0 + ((v1 + 4) * 2 + (3 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (3 + (0 + ((v1 + 4) * 2 + (5 + ((v0 + 1) * 2 + (3))))))))))))) = 2 * v0 + 4 * v1 + 4 * v2 + 51 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_091_p0 _ _ _) (steps_seq trans (cross_r trans meet_091_p1 (v1 + 4) _ _) (steps_seq trans (meet_091_p2 _ _ _) (steps_seq trans (meet_091_p3 _ _ _) (steps_seq trans (cross_r trans meet_091_p1 (v2 + 3) _ _) (steps_seq trans (meet_091_p4 _ _ _) (steps_seq trans (meet_091_p5 _ _ _) (steps_seq trans (cross_l trans meet_091_p6 (v2 + 2) _ _) (steps_seq trans (meet_091_p7 _ _) (steps_seq trans (meet_091_p8 _ _ _) (steps_seq trans (cross_l trans meet_091_p9 (v1 + 4) _ _) (steps_seq trans (meet_091_p10 _ _ _) (steps_seq trans (cross_l trans meet_091_p6 (v0 + 1) _ _) (meet_091_p11 _)))))))))))))))

theorem meet_092_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v0 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v0 + 4) [false, true] (cons false (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons false (rep (v0 + 4) [true, false] (R)) = rep (v0 + 4) [false, true] (cons false (R)) from
    rep_rotate (v0 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_092_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_092_p2 : ∀ v0 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v0 + 4) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v0 + 3) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_092_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v0 + 3) [true, true] (L)), R, .C⟩ = some ⟨rep (v0 + 3) [true, true] (cons true (L)), R, .C⟩ := fun v0 L R => by
  simp only [steps_zero, show cons true (rep (v0 + 3) [true, true] (L)) = rep (v0 + 3) [true, true] (cons true (L)) from
    rep_rotate (v0 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_092_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_092_p5 : ∀ R : Tape, steps 5 ⟨cons true (blank), cons true (R), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .A⟩ := fun _ => rfl

/-- Rule 92 (first used at step 370437): `0^inf  A>  0 (10)^(v0+4) 1^2 0^2 R` reaches `0^inf  A>  0 1 0^3 1 (01)^(v0+3) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_092 (v0 : Nat) (R : Tape) :
    steps (4 * v0 + 28) ⟨blank, cons false (rep (v0 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons false (cons false (cons true (rep (v0 + 3) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))), .A⟩ := by
  have hn : 0 + ((v0 + 4) * 2 + (9 + (0 + ((v0 + 3) * 2 + (5))))) = 4 * v0 + 28 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_092_p0 _ _ _) (steps_seq trans (cross_r trans meet_092_p1 (v0 + 4) _ _) (steps_seq trans (meet_092_p2 _ _ _) (steps_seq trans (meet_092_p3 _ _ _) (steps_seq trans (cross_l trans meet_092_p4 (v0 + 3) _ _) (meet_092_p5 _)))))))

theorem meet_093_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 1 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons true (L), rep (v1 + 4) [true, false] (R), .B⟩ := fun _ _ _ => rfl
theorem meet_093_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .B⟩ = some ⟨app [] (app [true, true] L), R, .B⟩ := fun _ _ => rfl
theorem meet_093_p2 : ∀ L R : Tape, steps 16 ⟨L, cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .B⟩ = some ⟨L, cons true (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))), .D⟩ := fun _ _ => rfl
theorem meet_093_p3 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_093_p4 : ∀ v0 : Nat, ∀ L R : Tape, steps 4 ⟨cons true (cons false (rep (v0 + 2) [false, false] (L))), cons true (R), .D⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 93 (first used at step 3109522): `L (00)^(v0+2) 0  A>  0 (10)^(v1+4) 1 (10)^2 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 (10)^2 (10)^(v1+4) 0^2 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_093 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 37) ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (rep (v1 + 4) [true, false] (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R)))))))))))))), .A⟩ := by
  have hn : 1 + ((v1 + 4) * 2 + (16 + ((v1 + 4) * 2 + (4)))) = 4 * v1 + 37 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_093_p0 _ _ _) (steps_seq trans (cross_r trans meet_093_p1 (v1 + 4) _ _) (steps_seq trans (meet_093_p2 _ _) (steps_seq trans (cross_l trans meet_093_p3 (v1 + 4) _ _) (meet_093_p4 _ _ _))))))

theorem meet_094_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 24 ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R))))))))))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 94 (first used at step 3109779): `L (00)^(v0+2)  A>  0 1 0 1^3 0 1^2 0^3 R` reaches `L (00)^(v0)  A>  0 1 0^3 1^2 0^3 1 0^2 1^2 0 R`, the next left turn. -/
theorem meet_094 (v0 : Nat) (L R : Tape) :
    steps (24) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons false (R)))))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons true (cons false (R)))))))))))))))), .A⟩ := by
  have hn : 24 = 24 := by omega
  exact steps_congr trans hn ((meet_094_p0 _ _ _))

theorem meet_095_p0 : ∀ L R : Tape, steps 18 ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (R))))))))))))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (cons true (cons true (L)))))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := fun _ _ => rfl

/-- Rule 95 (first used at step 3109897): `L 1^2  A>  0 (10)^2 1^3 (10)^2 0 R` reaches `L 1^8  A>  0 (10)^2 1^2 R`, the next left turn. -/
theorem meet_095 (L R : Tape) :
    steps (18) ⟨cons true (cons true (L)), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons false (R))))))))))))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (L)))))))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := by
  have hn : 18 = 18 := by omega
  exact steps_congr trans hn ((meet_095_p0 _ _))

theorem meet_096_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨L, cons false (cons true (cons false (cons true (cons false (rep (v1 + 2) [true, true] (R)))))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (cons true (cons true (L)))))), cons true (rep (v1 + 1) [true, true] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_096_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons true (rep (v1 + 1) [true, true] (R)), .A⟩ = some ⟨L, rep (v1 + 1) [true, true] (cons true (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 1) [true, true] (R)) = rep (v1 + 1) [true, true] (cons true (R)) from
    rep_rotate (v1 + 1) [true] [true, true] [true, true] rfl (R)]
theorem meet_096_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_096_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨rep (v1 + 1) [false, false] (L), cons true (cons false (cons false (R))), .A⟩ = some ⟨rep (v1) [false, false] (L), cons false (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 96 (first used at step 3109915): `L (11)^(v0+2)  A>  0 (10)^2 (11)^(v1+2) 0^2 R` reaches `L (11)^(v0+2) 1^6 (00)^(v1)  A>  0 1 0 1^2 R`, the next left turn. -/
theorem meet_096 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 14) ⟨rep (v0 + 2) [true, true] (L), cons false (cons true (cons false (cons true (cons false (rep (v1 + 2) [true, true] (cons false (cons false (R)))))))), .A⟩ = some ⟨rep (v1) [false, false] (cons true (cons true (cons true (cons true (cons true (cons true (rep (v0 + 2) [true, true] (L)))))))), cons false (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 6 + (0 + ((v1 + 1) * 2 + (6))) = 2 * v1 + 14 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_096_p0 _ _ _) (steps_seq trans (meet_096_p1 _ _ _) (steps_seq trans (cross_r trans meet_096_p2 (v1 + 1) _ _) (meet_096_p3 _ _ _)))))

theorem meet_097_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨L, cons false (cons true (cons false (cons true (cons true (rep (v1 + 4) [true, false] (R)))))), .A⟩ = some ⟨cons false (cons false (cons true (cons true (cons true (cons true (L)))))), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_097_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_097_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_097_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v1 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_097_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_097_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_097_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 11 ⟨cons true (cons false (cons false (cons true (cons true (cons true (cons true (rep (v0 + 2) [false, false] (L)))))))), cons true (R), .C⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (R)))))))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 97 (first used at step 3109933): `L (00)^(v0+2)  A>  0 1 0 1^2 (10)^(v1+4) 1^2 0^3 R` reaches `L (00)^(v0)  A>  0 1 0^3 1^2 0^4 1 (01)^(v1+2) 1 0^2 1^2 0 R`, the next left turn. -/
theorem meet_097 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 36) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons false (cons false (R))))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (rep (v1 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (cons false (R))))))))))))))))))), .A⟩ := by
  have hn : 6 + (0 + ((v1 + 3) * 2 + (9 + (0 + ((v1 + 2) * 2 + (11)))))) = 4 * v1 + 36 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_097_p0 _ _ _) (steps_seq trans (meet_097_p1 _ _ _) (steps_seq trans (cross_r trans meet_097_p2 (v1 + 3) _ _) (steps_seq trans (meet_097_p3 _ _ _) (steps_seq trans (meet_097_p4 _ _ _) (steps_seq trans (cross_l trans meet_097_p5 (v1 + 2) _ _) (meet_097_p6 _ _ _))))))))

theorem meet_098_p0 : ∀ L R : Tape, steps 5 ⟨L, cons false (cons true (cons false (cons false (R)))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons true (R))), .D⟩ := fun _ _ => rfl
theorem meet_098_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .D⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .D⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_098_p2 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_098_p3 : ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (cons true (L)))), cons true (R), .D⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ => rfl

/-- Rule 98 (first used at step 3109969): `L (11)^(v0+2) 1 0^2 (11)^(v1+2)  A>  0 1 0^3 R` reaches `L (11)^(v0+2)  A>  1 (10)^2 (10)^(v1+2) 1^2 0 R`, the next left turn. -/
theorem meet_098 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 13) ⟨rep (v1 + 2) [true, true] (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L))))), cons false (cons true (cons false (cons false (cons false (R))))), .A⟩ = some ⟨rep (v0 + 2) [true, true] (L), cons true (cons true (cons false (cons true (cons false (rep (v1 + 2) [true, false] (cons true (cons true (cons false (R))))))))), .A⟩ := by
  have hn : 5 + (0 + ((v1 + 2) * 2 + (4))) = 2 * v1 + 13 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_098_p0 _ _) (steps_seq trans (meet_098_p1 _ _ _) (steps_seq trans (cross_l trans meet_098_p2 (v1 + 2) _ _) (meet_098_p3 _ _)))))

theorem meet_099_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_099_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_099_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_099_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 13 ⟨L, cons false (cons true (cons true (cons false (cons true (cons true (rep (v2 + 2) [false, false] (R))))))), .A⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons false (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R)))))))), .D⟩ := fun _ _ _ => rfl
theorem meet_099_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 3) [true, true] (L)), R, .D⟩ = some ⟨rep (v1 + 3) [true, true] (cons true (L)), R, .D⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 3) [true, true] (L)) = rep (v1 + 3) [true, true] (cons true (L)) from
    rep_rotate (v1 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_099_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_099_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (rep (v0 + 2) [true, true] (L)))), cons true (R), .D⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 99 (first used at step 3109992): `L (11)^(v0+2)  A>  1 (10)^(v1+4) 1^2 0 1^2 (00)^(v2+2) R` reaches `L (11)^(v0+1) 1  A>  1 (10)^2 (10)^(v1+3) 0 1 0^2 1^2 (00)^(v2+1) R`, the next left turn. -/
theorem meet_099 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (4 * v1 + 31) ⟨rep (v0 + 2) [true, true] (L), cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons true (cons true (rep (v2 + 2) [false, false] (R)))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (rep (v1 + 3) [true, false] (cons false (cons true (cons false (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (13 + (0 + ((v1 + 3) * 2 + (4)))))) = 4 * v1 + 31 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_099_p0 _ _ _) (steps_seq trans (meet_099_p1 _ _ _) (steps_seq trans (cross_r trans meet_099_p2 (v1 + 3) _ _) (steps_seq trans (meet_099_p3 _ _ _) (steps_seq trans (meet_099_p4 _ _ _) (steps_seq trans (cross_l trans meet_099_p5 (v1 + 3) _ _) (meet_099_p6 _ _ _))))))))

theorem meet_100_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_100_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_100_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_100_p3 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_100_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_100_p5 : ∀ L R : Tape, steps 3 ⟨cons false (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ => rfl

/-- Rule 100 (first used at step 3110043): `L (11)^(v0+2) 1  A>  1 (10)^(v1+4) 0 R` reaches `L (11)^(v0+2)  A>  1^2 0 1 (01)^(v1+3) 1 R`, the next left turn. -/
theorem meet_100 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 19) ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (rep (v1 + 4) [true, false] (cons false (R))), .A⟩ = some ⟨rep (v0 + 2) [true, true] (L), cons true (cons true (cons false (cons true (rep (v1 + 3) [false, true] (cons true (R)))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (2 + ((v1 + 3) * 2 + (3))))) = 4 * v1 + 19 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_100_p0 _ _ _) (steps_seq trans (meet_100_p1 _ _ _) (steps_seq trans (cross_r trans meet_100_p2 (v1 + 3) _ _) (steps_seq trans (meet_100_p3 _ _) (steps_seq trans (cross_l trans meet_100_p4 (v1 + 3) _ _) (meet_100_p5 _ _)))))))

theorem meet_101_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 30 ⟨cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L)))))), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))), .A⟩ = some ⟨cons true (rep (v1 + 1) [true, true] (L)), cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))))), .F⟩ := fun _ _ _ => rfl
theorem meet_101_p1 : ∀ L R : Tape, steps 1 ⟨cons true (L), cons true (R), .F⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_101_p2 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_101_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 101 (first used at step 3110127): `L (11)^(v0+2) 0^2 (11)^(v1+2) 1 0^2 1^2  A>  0 1 0 1^2 (10)^2 1^2 0^2 R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+1) 1 0^4 1 0 1^2 0^4 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_101 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 36) ⟨cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (L))))))))), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))))))), .A⟩ := by
  have hn : 30 + (1 + ((v1 + 1) * 2 + (3))) = 2 * v1 + 36 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_101_p0 _ _ _) (steps_seq trans (meet_101_p1 _ _) (steps_seq trans (cross_l trans meet_101_p2 (v1 + 1) _ _) (meet_101_p3 _ _ _)))))

theorem meet_102_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_102_p1 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_102_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_102_p3 : ∀ v2 v3 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (rep (v3 + 2) [false, false] (R)))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (rep (v3 + 1) [false, false] (R))))))), .C⟩ := fun _ _ _ _ => rfl
theorem meet_102_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_102_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_102_p6 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_102_p7 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 102 (first used at step 3110177): `L (11)^(v0+2) 0^2 (11)^(v1+2) 1  A>  1 (10)^(v2+4) 1^2 (00)^(v3+2) R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+1) 1 0^4 1 (01)^(v2+2) 1 0^2 1^2 (00)^(v3+1) R`, the next left turn. -/
theorem meet_102 (v0 v1 v2 v3 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 32) ⟨cons true (rep (v1 + 2) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (L))))), cons true (rep (v2 + 4) [true, false] (cons true (cons true (rep (v3 + 2) [false, false] (R))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (rep (v3 + 1) [false, false] (R)))))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (6 + ((v1 + 1) * 2 + (3)))))))) = 2 * v1 + 4 * v2 + 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_102_p0 _ _ _) (steps_seq trans (meet_102_p1 _ _ _) (steps_seq trans (cross_r trans meet_102_p2 (v2 + 3) _ _) (steps_seq trans (meet_102_p3 _ _ _ _) (steps_seq trans (meet_102_p4 _ _ _) (steps_seq trans (cross_l trans meet_102_p5 (v2 + 2) _ _) (steps_seq trans (meet_102_p6 _ _ _) (steps_seq trans (cross_l trans meet_102_p5 (v1 + 1) _ _) (meet_102_p7 _ _ _))))))))))

theorem meet_103_p0 : ∀ v1 v2 : Nat, ∀ L R : Tape, steps 23 ⟨cons true (rep (v1 + 2) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (rep (v2 + 2) [false, false] (R)))))))))), .A⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R))))))))))))))), .C⟩ := fun _ _ _ _ => rfl
theorem meet_103_p1 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_103_p2 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 103 (first used at step 3110231): `L (00)^(v0+2) 0 (11)^(v1+2) 1  A>  1 (10)^3 1^2 (00)^(v2+2) R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^4 1 0 1^2 0^2 1^2 (00)^(v2+1) R`, the next left turn. -/
theorem meet_103 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 28) ⟨cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L)))), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (rep (v2 + 2) [false, false] (R)))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R))))))))))))))))))), .A⟩ := by
  have hn : 23 + ((v1 + 1) * 2 + (3)) = 2 * v1 + 28 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_103_p0 _ _ _ _) (steps_seq trans (cross_l trans meet_103_p1 (v1 + 1) _ _) (meet_103_p2 _ _ _))))

theorem meet_104_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 24 ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R))))))))))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 104 (first used at step 3112869): `L (00)^(v0+2)  A>  0 1 0 1^3 0 1^2 0^2 R` reaches `L (00)^(v0)  A>  0 1 0^3 1^2 0^3 1 0^2 1^2 R`, the next left turn. -/
theorem meet_104 (v0 : Nat) (L R : Tape) :
    steps (24) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R))))))))))))))), .A⟩ := by
  have hn : 24 = 24 := by omega
  exact steps_congr trans hn ((meet_104_p0 _ _ _))

theorem meet_105_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 25 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (R))))))))))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 105 (first used at step 3112902): `L (00)^(v0+2) 0  A>  0 (10)^2 1^2 0 1^2 0^3 R` reaches `L (00)^(v0+1)  A>  0 (10)^4 0 1 0^2 1^2 0 R`, the next left turn. -/
theorem meet_105 (v0 : Nat) (L R : Tape) :
    steps (25) ⟨cons false (rep (v0 + 2) [false, false] (L)), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons false (R))))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (cons false (R)))))))))))))))), .A⟩ := by
  have hn : 25 = 25 := by omega
  exact steps_congr trans hn ((meet_105_p0 _ _ _))

theorem meet_106_p0 : ∀ v3 : Nat, ∀ L R : Tape, steps 6 ⟨L, cons false (cons true (cons false (cons true (cons true (rep (v3 + 4) [true, false] (R)))))), .A⟩ = some ⟨cons false (cons false (cons true (cons true (cons true (cons true (L)))))), cons false (rep (v3 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_106_p1 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v3 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v3 + 3) [false, true] (cons false (R)), .A⟩ := fun v3 L R => by
  simp only [steps_zero, show cons false (rep (v3 + 3) [true, false] (R)) = rep (v3 + 3) [false, true] (cons false (R)) from
    rep_rotate (v3 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_106_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_106_p3 : ∀ v3 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v3 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v3 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_106_p4 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v3 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v3 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v3 L R => by
  simp only [steps_zero, show cons true (rep (v3 + 2) [true, true] (L)) = rep (v3 + 2) [true, true] (cons true (L)) from
    rep_rotate (v3 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_106_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_106_p6 : ∀ v2 : Nat, ∀ L R : Tape, steps 12 ⟨cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (rep (v2 + 2) [true, true] (L)))))))))), cons true (R), .C⟩ = some ⟨cons true (rep (v2) [true, true] (L)), cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_106_p7 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2) [true, true] (L)) = rep (v2) [true, true] (cons true (L)) from
    rep_rotate (v2) [true] [true, true] [true, true] rfl (L)]
theorem meet_106_p8 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_106_p9 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 106 (first used at step 3112999): `L (00)^(v0+2) 0 (11)^(v1+2) 1 0^2 (11)^(v2+2) 0^2  A>  0 1 0 1^2 (10)^(v3+4) 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^4 1 (01)^(v2) 1 0^4 1^2 0^4 1 (01)^(v3+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_106 (v0 v1 v2 v3 : Nat) (L R : Tape) :
    steps (2 * v1 + 2 * v2 + 4 * v3 + 48) ⟨cons false (cons false (rep (v2 + 2) [true, true] (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L))))))))), cons false (cons true (cons false (cons true (cons true (rep (v3 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v2) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (rep (v3 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))))))))))))), .A⟩ := by
  have hn : 6 + (0 + ((v3 + 3) * 2 + (9 + (0 + ((v3 + 2) * 2 + (12 + (0 + ((v2) * 2 + (6 + ((v1 + 1) * 2 + (3))))))))))) = 2 * v1 + 2 * v2 + 4 * v3 + 48 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_106_p0 _ _ _) (steps_seq trans (meet_106_p1 _ _ _) (steps_seq trans (cross_r trans meet_106_p2 (v3 + 3) _ _) (steps_seq trans (meet_106_p3 _ _ _) (steps_seq trans (meet_106_p4 _ _ _) (steps_seq trans (cross_l trans meet_106_p5 (v3 + 2) _ _) (steps_seq trans (meet_106_p6 _ _ _) (steps_seq trans (meet_106_p7 _ _ _) (steps_seq trans (cross_l trans meet_106_p5 (v2) _ _) (steps_seq trans (meet_106_p8 _ _ _) (steps_seq trans (cross_l trans meet_106_p5 (v1 + 1) _ _) (meet_106_p9 _ _ _)))))))))))))

theorem meet_107_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 7 ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (rep (v2 + 4) [true, false] (R))))))), .A⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (L))))))), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_107_p1 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_107_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_107_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_107_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_107_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_107_p6 : ∀ v1 : Nat, ∀ L R : Tape, steps 16 ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))))))))))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (R))))))))))))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_107_p7 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 107 (first used at step 3113110): `L (00)^(v0+2) 0 (11)^(v1+2) 1 0^2 1^2 0  A>  0 (10)^2 1 (10)^(v2+4) 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^3 1 0^2 (10)^3 0^2 1 (01)^(v2+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_107 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 47) ⟨cons false (cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L))))))))), cons false (cons true (cons false (cons true (cons false (cons true (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))))))))))))), .A⟩ := by
  have hn : 7 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (16 + ((v1 + 1) * 2 + (3)))))))) = 2 * v1 + 4 * v2 + 47 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_107_p0 _ _ _) (steps_seq trans (meet_107_p1 _ _ _) (steps_seq trans (cross_r trans meet_107_p2 (v2 + 3) _ _) (steps_seq trans (meet_107_p3 _ _ _) (steps_seq trans (meet_107_p4 _ _ _) (steps_seq trans (cross_l trans meet_107_p5 (v2 + 2) _ _) (steps_seq trans (meet_107_p6 _ _ _) (steps_seq trans (cross_l trans meet_107_p5 (v1 + 1) _ _) (meet_107_p7 _ _ _))))))))))

theorem meet_108_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 4) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 4) [true, false] (R)) = rep (v1 + 4) [false, true] (cons false (R)) from
    rep_rotate (v1 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_108_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_108_p2 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 4) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v1 + 3) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_108_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 3) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 3) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 3) [true, true] (L)) = rep (v1 + 3) [true, true] (cons true (L)) from
    rep_rotate (v1 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_108_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_108_p5 : ∀ v0 : Nat, ∀ L R : Tape, steps 5 ⟨cons true (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 108 (first used at step 3113233): `L (00)^(v0+2)  A>  0 (10)^(v1+4) 1^2 0^3 R` reaches `L (00)^(v0)  A>  0 1 0^3 1 (01)^(v1+3) 1 0^2 1^2 0 R`, the next left turn. -/
theorem meet_108 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 28) ⟨rep (v0 + 2) [false, false] (L), cons false (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons false (cons false (R))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (rep (v1 + 3) [false, true] (cons true (cons false (cons false (cons true (cons true (cons false (R))))))))))))), .A⟩ := by
  have hn : 0 + ((v1 + 4) * 2 + (9 + (0 + ((v1 + 3) * 2 + (5))))) = 4 * v1 + 28 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_108_p0 _ _ _) (steps_seq trans (cross_r trans meet_108_p1 (v1 + 4) _ _) (steps_seq trans (meet_108_p2 _ _ _) (steps_seq trans (meet_108_p3 _ _ _) (steps_seq trans (cross_l trans meet_108_p4 (v1 + 3) _ _) (meet_108_p5 _ _ _)))))))

theorem meet_109_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 4) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 4) [true, false] (R)) = rep (v2 + 4) [false, true] (cons false (R)) from
    rep_rotate (v2 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_109_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_109_p2 : ∀ v3 : Nat, ∀ L R : Tape, steps 3 ⟨L, cons false (cons true (rep (v3 + 4) [true, false] (R))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons false (rep (v3 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_109_p3 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v3 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v3 + 3) [false, true] (cons false (R)), .A⟩ := fun v3 L R => by
  simp only [steps_zero, show cons false (rep (v3 + 3) [true, false] (R)) = rep (v3 + 3) [false, true] (cons false (R)) from
    rep_rotate (v3 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_109_p4 : ∀ v3 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v3 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v3 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_109_p5 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v3 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v3 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v3 L R => by
  simp only [steps_zero, show cons true (rep (v3 + 2) [true, true] (L)) = rep (v3 + 2) [true, true] (cons true (L)) from
    rep_rotate (v3 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_109_p6 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_109_p7 : ∀ L R : Tape, steps 3 ⟨cons true (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons false (cons false (cons true (R)))), .D⟩ := fun _ _ => rfl
theorem meet_109_p8 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 4) [true, true] (L)), R, .D⟩ = some ⟨rep (v2 + 4) [true, true] (cons true (L)), R, .D⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 4) [true, true] (L)) = rep (v2 + 4) [true, true] (cons true (L)) from
    rep_rotate (v2 + 4) [true] [true, true] [true, true] rfl (L)]
theorem meet_109_p9 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_109_p10 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨cons true (cons false (cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L)))))))), cons true (R), .D⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_109_p11 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 109 (first used at step 3118416): `L (00)^(v0+2) 0 (11)^(v1+2) 1 0^2 1^2 0  A>  0 (10)^(v2+4) 1 (10)^(v3+4) 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^3 1 0^2 1 0 (10)^(v2+4) 0^2 1 (01)^(v3+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_109 (v0 v1 v2 v3 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 4 * v3 + 55) ⟨cons false (cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L))))))))), cons false (rep (v2 + 4) [true, false] (cons true (rep (v3 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (rep (v2 + 4) [true, false] (cons false (cons false (cons true (rep (v3 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))))))), .A⟩ := by
  have hn : 0 + ((v2 + 4) * 2 + (3 + (0 + ((v3 + 3) * 2 + (9 + (0 + ((v3 + 2) * 2 + (3 + (0 + ((v2 + 4) * 2 + (9 + ((v1 + 1) * 2 + (3))))))))))))) = 2 * v1 + 4 * v2 + 4 * v3 + 55 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_109_p0 _ _ _) (steps_seq trans (cross_r trans meet_109_p1 (v2 + 4) _ _) (steps_seq trans (meet_109_p2 _ _ _) (steps_seq trans (meet_109_p3 _ _ _) (steps_seq trans (cross_r trans meet_109_p1 (v3 + 3) _ _) (steps_seq trans (meet_109_p4 _ _ _) (steps_seq trans (meet_109_p5 _ _ _) (steps_seq trans (cross_l trans meet_109_p6 (v3 + 2) _ _) (steps_seq trans (meet_109_p7 _ _) (steps_seq trans (meet_109_p8 _ _ _) (steps_seq trans (cross_l trans meet_109_p9 (v2 + 4) _ _) (steps_seq trans (meet_109_p10 _ _ _) (steps_seq trans (cross_l trans meet_109_p6 (v1 + 1) _ _) (meet_109_p11 _ _ _)))))))))))))))

theorem meet_110_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨L, cons true (cons true (cons false (cons true (rep (v1 + 2) [true, true] (R))))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (L)))), rep (v1 + 2) [true, true] (R), .A⟩ := fun _ _ _ => rfl
theorem meet_110_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_110_p2 : ∀ v1 : Nat, ∀ L R : Tape, steps 10 ⟨rep (v1 + 2) [false, false] (L), cons true (cons false (cons true (cons false (cons false (R))))), .A⟩ = some ⟨rep (v1 + 1) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 110 (first used at step 27824647): `L (11)^(v0+2) 1  A>  1^2 0 1 (11)^(v1+2) (10)^2 0 R` reaches `L (11)^(v0+2) 1 0^2 1^2 (00)^(v1+1)  A>  0 (10)^2 1^2 R`, the next left turn. -/
theorem meet_110 (v0 v1 : Nat) (L R : Tape) :
    steps (2 * v1 + 18) ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 2) [true, true] (cons true (cons false (cons true (cons false (cons false (R)))))))))), .A⟩ = some ⟨rep (v1 + 1) [false, false] (cons true (cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L))))))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))), .A⟩ := by
  have hn : 4 + ((v1 + 2) * 2 + (10)) = 2 * v1 + 18 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_110_p0 _ _ _) (steps_seq trans (cross_r trans meet_110_p1 (v1 + 2) _ _) (meet_110_p2 _ _ _))))

theorem meet_111_p0 : ∀ L R : Tape, steps 21 ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons false (R)))))))))))))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (cons true (L))))), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (R))))))))), .A⟩ := fun _ _ => rfl

/-- Rule 111 (first used at step 27840351): `L (00)^(v0+2)  A>  0 (10)^2 1^2 (10)^3 0^2 R` reaches `L (00)^(v0+2) 1^5  A>  1 (10)^3 1^2 0 R`, the next left turn. -/
theorem meet_111 (v0 : Nat) (L R : Tape) :
    steps (21) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (R))))))))))))))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (cons true (rep (v0 + 2) [false, false] (L)))))), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (R)))))))))), .A⟩ := by
  have hn : 21 = 21 := by omega
  exact steps_congr trans hn ((meet_111_p0 _ _))

theorem meet_112_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨L, cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (v1 + 4) [true, false] (R))))))))), .A⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (L))))))))), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_112_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_112_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_112_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v1 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_112_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_112_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_112_p6 : ∀ L R : Tape, steps 11 ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (L))))))))))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (R)))))))))))), .A⟩ := fun _ _ => rfl

/-- Rule 112 (first used at step 27840372): `L (11)^(v0+2) 1  A>  1 (10)^3 1 (10)^(v1+4) 1^2 0^2 R` reaches `L (11)^(v0+2)  A>  1 (10)^4 0^2 1 (01)^(v1+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_112 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 39) ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons false (R))))))))))))), .A⟩ = some ⟨rep (v0 + 2) [true, true] (L), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (cons true (rep (v1 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))), .A⟩ := by
  have hn : 9 + (0 + ((v1 + 3) * 2 + (9 + (0 + ((v1 + 2) * 2 + (11)))))) = 4 * v1 + 39 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_112_p0 _ _ _) (steps_seq trans (meet_112_p1 _ _ _) (steps_seq trans (cross_r trans meet_112_p2 (v1 + 3) _ _) (steps_seq trans (meet_112_p3 _ _ _) (steps_seq trans (meet_112_p4 _ _ _) (steps_seq trans (cross_l trans meet_112_p5 (v1 + 2) _ _) (meet_112_p6 _ _))))))))

theorem meet_113_p0 : ∀ v0 v1 : Nat, ∀ L R : Tape, steps 28 ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (rep (v1 + 2) [false, false] (R)))))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (rep (v1 + 1) [false, false] (R)))))))))))))))))), .A⟩ := fun _ _ _ _ => rfl

/-- Rule 113 (first used at step 27840685): `L (00)^(v0+2)  A>  0 1 0 1^2 (10)^2 1^2 (00)^(v1+2) R` reaches `L (00)^(v0)  A>  0 1 0^3 1^2 0^4 1^2 0^2 1^2 (00)^(v1+1) R`, the next left turn. -/
theorem meet_113 (v0 v1 : Nat) (L R : Tape) :
    steps (28) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons true (rep (v1 + 2) [false, false] (R)))))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (rep (v1 + 1) [false, false] (R)))))))))))))))))), .A⟩ := by
  have hn : 28 = 28 := by omega
  exact steps_congr trans hn ((meet_113_p0 _ _ _ _))

theorem meet_114_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 25 ⟨cons false (cons false (cons false (L))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (rep (v0 + 2) [false, false] (R))))))))))), .A⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (rep (v0 + 1) [false, false] (R)))))))))))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 114 (first used at step 27840722): `L 0^3  A>  0 (10)^2 1^2 0 1^2 (00)^(v0+2) R` reaches `L  A>  0 (10)^4 0 1 0^2 1^2 (00)^(v0+1) R`, the next left turn. -/
theorem meet_114 (v0 : Nat) (L R : Tape) :
    steps (25) ⟨cons false (cons false (cons false (L))), cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true (rep (v0 + 2) [false, false] (R))))))))))), .A⟩ = some ⟨L, cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (rep (v0 + 1) [false, false] (R)))))))))))))))), .A⟩ := by
  have hn : 25 = 25 := by omega
  exact steps_congr trans hn ((meet_114_p0 _ _ _))

theorem meet_115_p0 : ∀ v0 : Nat, ∀ L R : Tape, steps 4 ⟨L, cons false (cons true (cons false (rep (v0 + 2) [true, true] (R)))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (L)))), cons true (rep (v0 + 1) [true, true] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_115_p1 : ∀ v0 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons true (rep (v0 + 1) [true, true] (R)), .A⟩ = some ⟨L, rep (v0 + 1) [true, true] (cons true (R)), .A⟩ := fun v0 L R => by
  simp only [steps_zero, show cons true (rep (v0 + 1) [true, true] (R)) = rep (v0 + 1) [true, true] (cons true (R)) from
    rep_rotate (v0 + 1) [true] [true, true] [true, true] rfl (R)]
theorem meet_115_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_115_p3 : ∀ v0 : Nat, ∀ L R : Tape, steps 6 ⟨rep (v0 + 1) [false, false] (L), cons true (cons false (cons false (R))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons true (cons true (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 115 (first used at step 27840803): `L 1^2  A>  0 1 0 (11)^(v0+2) 0^2 R` reaches `L 1^6 (00)^(v0)  A>  0 1 0 1^2 R`, the next left turn. -/
theorem meet_115 (v0 : Nat) (L R : Tape) :
    steps (2 * v0 + 12) ⟨cons true (cons true (L)), cons false (cons true (cons false (rep (v0 + 2) [true, true] (cons false (cons false (R)))))), .A⟩ = some ⟨rep (v0) [false, false] (cons true (cons true (cons true (cons true (cons true (cons true (L))))))), cons false (cons true (cons false (cons true (cons true (R))))), .A⟩ := by
  have hn : 4 + (0 + ((v0 + 1) * 2 + (6))) = 2 * v0 + 12 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_115_p0 _ _ _) (steps_seq trans (meet_115_p1 _ _ _) (steps_seq trans (cross_r trans meet_115_p2 (v0 + 1) _ _) (meet_115_p3 _ _ _)))))

theorem meet_116_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 4 ⟨L, cons false (cons true (cons false (rep (v1 + 2) [true, true] (R)))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (L)))), cons true (rep (v1 + 1) [true, true] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_116_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons true (rep (v1 + 1) [true, true] (R)), .A⟩ = some ⟨L, rep (v1 + 1) [true, true] (cons true (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 1) [true, true] (R)) = rep (v1 + 1) [true, true] (cons true (R)) from
    rep_rotate (v1 + 1) [true] [true, true] [true, true] rfl (R)]
theorem meet_116_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ := fun _ _ => rfl
theorem meet_116_p3 : ∀ v1 v2 : Nat, ∀ L R : Tape, steps 6 ⟨rep (v1 + 1) [false, false] (L), cons true (rep (v2 + 2) [false, false] (R)), .A⟩ = some ⟨rep (v1) [false, false] (L), cons false (cons true (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R)))))), .A⟩ := fun _ _ _ _ => rfl

/-- Rule 116 (first used at step 27840827): `L (11)^(v0+2)  A>  0 1 0 (11)^(v1+2) (00)^(v2+2) R` reaches `L (11)^(v0+2) 1^4 (00)^(v1)  A>  0 1 0 1^2 (00)^(v2+1) R`, the next left turn. -/
theorem meet_116 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 12) ⟨rep (v0 + 2) [true, true] (L), cons false (cons true (cons false (rep (v1 + 2) [true, true] (rep (v2 + 2) [false, false] (R))))), .A⟩ = some ⟨rep (v1) [false, false] (cons true (cons true (cons true (cons true (rep (v0 + 2) [true, true] (L)))))), cons false (cons true (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R)))))), .A⟩ := by
  have hn : 4 + (0 + ((v1 + 1) * 2 + (6))) = 2 * v1 + 12 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_116_p0 _ _ _) (steps_seq trans (meet_116_p1 _ _ _) (steps_seq trans (cross_r trans meet_116_p2 (v1 + 1) _ _) (meet_116_p3 _ _ _ _)))))

theorem meet_117_p0 : ∀ L R : Tape, steps 11 ⟨L, cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))), .A⟩ = some ⟨cons true (L), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ => rfl
theorem meet_117_p1 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_117_p2 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_117_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_117_p4 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 117 (first used at step 27840839): `L (11)^(v0+2) 0^2 (11)^(v1+2) 1 0^2 (11)^(v2+2)  A>  0 1 0 1^2 0^2 R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+1) 1 0^4 1 (01)^(v2+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_117 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 2 * v2 + 26) ⟨rep (v2 + 2) [true, true] (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (L)))))))), cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))), .A⟩ := by
  have hn : 11 + (0 + ((v2 + 2) * 2 + (6 + ((v1 + 1) * 2 + (3))))) = 2 * v1 + 2 * v2 + 26 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_117_p0 _ _) (steps_seq trans (meet_117_p1 _ _ _) (steps_seq trans (cross_l trans meet_117_p2 (v2 + 2) _ _) (steps_seq trans (meet_117_p3 _ _ _) (steps_seq trans (cross_l trans meet_117_p2 (v1 + 1) _ _) (meet_117_p4 _ _ _)))))))

theorem meet_118_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_118_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_118_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_118_p3 : ∀ L R : Tape, steps 2 ⟨L, cons false (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (R)), .C⟩ := fun _ _ => rfl
theorem meet_118_p4 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_118_p5 : ∀ L R : Tape, steps 3 ⟨cons false (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ => rfl

/-- Rule 118 (first used at step 27999041): `L (11)^(v0+2) 1  A>  1 (10)^(v1+4) 0^2 R` reaches `L (11)^(v0+2)  A>  1^2 0 1 (01)^(v1+3) 1 0 R`, the next left turn. -/
theorem meet_118 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 19) ⟨cons true (rep (v0 + 2) [true, true] (L)), cons true (rep (v1 + 4) [true, false] (cons false (cons false (R)))), .A⟩ = some ⟨rep (v0 + 2) [true, true] (L), cons true (cons true (cons false (cons true (rep (v1 + 3) [false, true] (cons true (cons false (R))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (2 + ((v1 + 3) * 2 + (3))))) = 4 * v1 + 19 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_118_p0 _ _ _) (steps_seq trans (meet_118_p1 _ _ _) (steps_seq trans (cross_r trans meet_118_p2 (v1 + 3) _ _) (steps_seq trans (meet_118_p3 _ _) (steps_seq trans (cross_l trans meet_118_p4 (v1 + 3) _ _) (meet_118_p5 _ _)))))))

theorem meet_119_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_119_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_119_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_119_p3 : ∀ L R : Tape, steps 13 ⟨L, cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨cons true (L), cons true (cons false (cons true (cons false (cons false (cons true (cons true (R))))))), .D⟩ := fun _ _ => rfl
theorem meet_119_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 3) [true, true] (L)), R, .D⟩ = some ⟨rep (v1 + 3) [true, true] (cons true (L)), R, .D⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 3) [true, true] (L)) = rep (v1 + 3) [true, true] (cons true (L)) from
    rep_rotate (v1 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_119_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_119_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (rep (v0 + 2) [true, true] (L)))), cons true (R), .D⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 119 (first used at step 28000092): `L (11)^(v0+2)  A>  1 (10)^(v1+4) 1^2 0 1^2 0^2 R` reaches `L (11)^(v0+1) 1  A>  1 (10)^2 (10)^(v1+3) 0 1 0^2 1^2 R`, the next left turn. -/
theorem meet_119 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 31) ⟨rep (v0 + 2) [true, true] (L), cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (rep (v1 + 3) [true, false] (cons false (cons true (cons false (cons false (cons true (cons true (R)))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (13 + (0 + ((v1 + 3) * 2 + (4)))))) = 4 * v1 + 31 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_119_p0 _ _ _) (steps_seq trans (meet_119_p1 _ _ _) (steps_seq trans (cross_r trans meet_119_p2 (v1 + 3) _ _) (steps_seq trans (meet_119_p3 _ _) (steps_seq trans (meet_119_p4 _ _ _) (steps_seq trans (cross_l trans meet_119_p5 (v1 + 3) _ _) (meet_119_p6 _ _ _))))))))

theorem meet_120_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 4) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 4) [true, false] (R)) = rep (v2 + 4) [false, true] (cons false (R)) from
    rep_rotate (v2 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_120_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_120_p2 : ∀ v3 : Nat, ∀ L R : Tape, steps 3 ⟨L, cons false (cons true (rep (v3 + 4) [true, false] (R))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons false (rep (v3 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_120_p3 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v3 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v3 + 3) [false, true] (cons false (R)), .A⟩ := fun v3 L R => by
  simp only [steps_zero, show cons false (rep (v3 + 3) [true, false] (R)) = rep (v3 + 3) [false, true] (cons false (R)) from
    rep_rotate (v3 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_120_p4 : ∀ v3 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v3 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v3 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_120_p5 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v3 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v3 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v3 L R => by
  simp only [steps_zero, show cons true (rep (v3 + 2) [true, true] (L)) = rep (v3 + 2) [true, true] (cons true (L)) from
    rep_rotate (v3 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_120_p6 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_120_p7 : ∀ L R : Tape, steps 3 ⟨cons true (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons false (cons false (cons true (R)))), .D⟩ := fun _ _ => rfl
theorem meet_120_p8 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 4) [true, true] (L)), R, .D⟩ = some ⟨rep (v2 + 4) [true, true] (cons true (L)), R, .D⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 4) [true, true] (L)) = rep (v2 + 4) [true, true] (cons true (L)) from
    rep_rotate (v2 + 4) [true] [true, true] [true, true] rfl (L)]
theorem meet_120_p9 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_120_p10 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨cons true (cons false (cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L)))))))), cons true (R), .D⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (R)))))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_120_p11 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 120 (first used at step 28026318): `L (11)^(v0+2) 0^2 (11)^(v1+2) 1 0^2 1^2 0  A>  0 (10)^(v2+4) 1 (10)^(v3+4) 1^2 0^2 R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+1) 1 0^3 1 0^2 1 0 (10)^(v2+4) 0^2 1 (01)^(v3+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_120 (v0 v1 v2 v3 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 4 * v3 + 55) ⟨cons false (cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (L)))))))))), cons false (rep (v2 + 4) [true, false] (cons true (rep (v3 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (rep (v2 + 4) [true, false] (cons false (cons false (cons true (rep (v3 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))))))), .A⟩ := by
  have hn : 0 + ((v2 + 4) * 2 + (3 + (0 + ((v3 + 3) * 2 + (9 + (0 + ((v3 + 2) * 2 + (3 + (0 + ((v2 + 4) * 2 + (9 + ((v1 + 1) * 2 + (3))))))))))))) = 2 * v1 + 4 * v2 + 4 * v3 + 55 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_120_p0 _ _ _) (steps_seq trans (cross_r trans meet_120_p1 (v2 + 4) _ _) (steps_seq trans (meet_120_p2 _ _ _) (steps_seq trans (meet_120_p3 _ _ _) (steps_seq trans (cross_r trans meet_120_p1 (v3 + 3) _ _) (steps_seq trans (meet_120_p4 _ _ _) (steps_seq trans (meet_120_p5 _ _ _) (steps_seq trans (cross_l trans meet_120_p6 (v3 + 2) _ _) (steps_seq trans (meet_120_p7 _ _) (steps_seq trans (meet_120_p8 _ _ _) (steps_seq trans (cross_l trans meet_120_p9 (v2 + 4) _ _) (steps_seq trans (meet_120_p10 _ _ _) (steps_seq trans (cross_l trans meet_120_p6 (v1 + 1) _ _) (meet_120_p11 _ _ _)))))))))))))))

theorem meet_121_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_121_p1 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_121_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_121_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_121_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_121_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_121_p6 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_121_p7 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 121 (first used at step 28027289): `L (00)^(v0+2) 0 (11)^(v1+2) 1  A>  1 (10)^(v2+4) 1^2 0^3 R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^4 1 (01)^(v2+2) 1 0^2 1^2 0 R`, the next left turn. -/
theorem meet_121 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 32) ⟨cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L)))), cons true (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons false (cons false (R))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (cons false (R)))))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (6 + ((v1 + 1) * 2 + (3)))))))) = 2 * v1 + 4 * v2 + 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_121_p0 _ _ _) (steps_seq trans (meet_121_p1 _ _ _) (steps_seq trans (cross_r trans meet_121_p2 (v2 + 3) _ _) (steps_seq trans (meet_121_p3 _ _ _) (steps_seq trans (meet_121_p4 _ _ _) (steps_seq trans (cross_l trans meet_121_p5 (v2 + 2) _ _) (steps_seq trans (meet_121_p6 _ _ _) (steps_seq trans (cross_l trans meet_121_p5 (v1 + 1) _ _) (meet_121_p7 _ _ _))))))))))

theorem meet_122_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 6 ⟨L, cons false (cons true (cons false (cons true (cons true (rep (v2 + 4) [true, false] (R)))))), .A⟩ = some ⟨cons false (cons false (cons true (cons true (cons true (cons true (L)))))), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_122_p1 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_122_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_122_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_122_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_122_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_122_p6 : ∀ v1 : Nat, ∀ L R : Tape, steps 14 ⟨cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))))))))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))))))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_122_p7 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 122 (first used at step 249347729): `L (00)^(v0+2) 0 (11)^(v1+2) 1 0^2 1^2  A>  0 1 0 1^2 (10)^(v2+4) 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^4 1 0 1^2 0^4 1 (01)^(v2+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_122 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 44) ⟨cons true (cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L)))))))), cons false (cons true (cons false (cons true (cons true (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))))))))))), .A⟩ := by
  have hn : 6 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (14 + ((v1 + 1) * 2 + (3)))))))) = 2 * v1 + 4 * v2 + 44 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_122_p0 _ _ _) (steps_seq trans (meet_122_p1 _ _ _) (steps_seq trans (cross_r trans meet_122_p2 (v2 + 3) _ _) (steps_seq trans (meet_122_p3 _ _ _) (steps_seq trans (meet_122_p4 _ _ _) (steps_seq trans (cross_l trans meet_122_p5 (v2 + 2) _ _) (steps_seq trans (meet_122_p6 _ _ _) (steps_seq trans (cross_l trans meet_122_p5 (v1 + 1) _ _) (meet_122_p7 _ _ _))))))))))

theorem meet_123_p0 : ∀ v3 : Nat, ∀ L R : Tape, steps 6 ⟨L, cons false (cons true (cons false (cons true (cons true (rep (v3 + 4) [true, false] (R)))))), .A⟩ = some ⟨cons false (cons false (cons true (cons true (cons true (cons true (L)))))), cons false (rep (v3 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_123_p1 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v3 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v3 + 3) [false, true] (cons false (R)), .A⟩ := fun v3 L R => by
  simp only [steps_zero, show cons false (rep (v3 + 3) [true, false] (R)) = rep (v3 + 3) [false, true] (cons false (R)) from
    rep_rotate (v3 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_123_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_123_p3 : ∀ v3 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v3 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v3 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_123_p4 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v3 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v3 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v3 L R => by
  simp only [steps_zero, show cons true (rep (v3 + 2) [true, true] (L)) = rep (v3 + 2) [true, true] (cons true (L)) from
    rep_rotate (v3 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_123_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_123_p6 : ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (cons true (cons true (L)))))), cons true (R), .C⟩ = some ⟨L, cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ => rfl
theorem meet_123_p7 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_123_p8 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_123_p9 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 123 (first used at step 249349543): `L (11)^(v0+2) 0^2 (11)^(v1+2) 1 0^2 (11)^(v2+2)  A>  0 1 0 1^2 (10)^(v3+4) 1^2 0^2 R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+1) 1 0^4 1 (01)^(v2+2) 1 0^4 1 (01)^(v3+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_123 (v0 v1 v2 v3 : Nat) (L R : Tape) :
    steps (2 * v1 + 2 * v2 + 4 * v3 + 46) ⟨rep (v2 + 2) [true, true] (cons false (cons false (cons true (rep (v1 + 2) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (L)))))))), cons false (cons true (cons false (cons true (cons true (rep (v3 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v3 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))))))), .A⟩ := by
  have hn : 6 + (0 + ((v3 + 3) * 2 + (9 + (0 + ((v3 + 2) * 2 + (6 + (0 + ((v2 + 2) * 2 + (6 + ((v1 + 1) * 2 + (3))))))))))) = 2 * v1 + 2 * v2 + 4 * v3 + 46 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_123_p0 _ _ _) (steps_seq trans (meet_123_p1 _ _ _) (steps_seq trans (cross_r trans meet_123_p2 (v3 + 3) _ _) (steps_seq trans (meet_123_p3 _ _ _) (steps_seq trans (meet_123_p4 _ _ _) (steps_seq trans (cross_l trans meet_123_p5 (v3 + 2) _ _) (steps_seq trans (meet_123_p6 _ _) (steps_seq trans (meet_123_p7 _ _ _) (steps_seq trans (cross_l trans meet_123_p5 (v2 + 2) _ _) (steps_seq trans (meet_123_p8 _ _ _) (steps_seq trans (cross_l trans meet_123_p5 (v1 + 1) _ _) (meet_123_p9 _ _ _)))))))))))))

theorem meet_124_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_124_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_124_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_124_p3 : ∀ L R : Tape, steps 21 ⟨L, cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))))), .A⟩ = some ⟨cons true (L), cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))))), .D⟩ := fun _ _ => rfl
theorem meet_124_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 3) [true, true] (L)), R, .D⟩ = some ⟨rep (v1 + 3) [true, true] (cons true (L)), R, .D⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 3) [true, true] (L)) = rep (v1 + 3) [true, true] (cons true (L)) from
    rep_rotate (v1 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_124_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_124_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (rep (v0 + 2) [true, true] (L)))), cons true (R), .D⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 124 (first used at step 249355348): `L (11)^(v0+2)  A>  1 (10)^(v1+4) 1 (10)^3 1^2 0^2 R` reaches `L (11)^(v0+1) 1  A>  1 (10)^2 (10)^(v1+3) 0^2 1 0 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_124 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 39) ⟨rep (v0 + 2) [true, true] (L), cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (rep (v1 + 3) [true, false] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (21 + (0 + ((v1 + 3) * 2 + (4)))))) = 4 * v1 + 39 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_124_p0 _ _ _) (steps_seq trans (meet_124_p1 _ _ _) (steps_seq trans (cross_r trans meet_124_p2 (v1 + 3) _ _) (steps_seq trans (meet_124_p3 _ _) (steps_seq trans (meet_124_p4 _ _ _) (steps_seq trans (cross_l trans meet_124_p5 (v1 + 3) _ _) (meet_124_p6 _ _ _))))))))

theorem meet_125_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_125_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_125_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_125_p3 : ∀ L R : Tape, steps 17 ⟨L, cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R)))))))))), .A⟩ = some ⟨cons true (L), cons true (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R))))))))), .D⟩ := fun _ _ => rfl
theorem meet_125_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 3) [true, true] (L)), R, .D⟩ = some ⟨rep (v1 + 3) [true, true] (cons true (L)), R, .D⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 3) [true, true] (L)) = rep (v1 + 3) [true, true] (cons true (L)) from
    rep_rotate (v1 + 3) [true] [true, true] [true, true] rfl (L)]
theorem meet_125_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_125_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 4 ⟨cons true (cons false (cons false (rep (v0 + 2) [true, true] (L)))), cons true (R), .D⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (R))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 125 (first used at step 249355450): `L (11)^(v0+2)  A>  1 (10)^(v1+4) 1 (10)^2 1^2 0^2 R` reaches `L (11)^(v0+1) 1  A>  1 (10)^2 (10)^(v1+3) 0^2 1^2 0^2 1^2 R`, the next left turn. -/
theorem meet_125 (v0 v1 : Nat) (L R : Tape) :
    steps (4 * v1 + 35) ⟨rep (v0 + 2) [true, true] (L), cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons false (R))))))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (rep (v1 + 3) [true, false] (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (R)))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (17 + (0 + ((v1 + 3) * 2 + (4)))))) = 4 * v1 + 35 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_125_p0 _ _ _) (steps_seq trans (meet_125_p1 _ _ _) (steps_seq trans (cross_r trans meet_125_p2 (v1 + 3) _ _) (steps_seq trans (meet_125_p3 _ _) (steps_seq trans (meet_125_p4 _ _ _) (steps_seq trans (cross_l trans meet_125_p5 (v1 + 3) _ _) (meet_125_p6 _ _ _))))))))

theorem meet_126_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨L, cons false (cons true (cons false (cons true (cons true (rep (v1 + 4) [true, false] (R)))))), .A⟩ = some ⟨cons false (cons false (cons true (cons true (cons true (cons true (L)))))), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_126_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_126_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_126_p3 : ∀ v1 v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 3) [true, true] (L), cons false (cons true (cons true (rep (v2 + 2) [false, false] (R)))), .A⟩ = some ⟨cons true (rep (v1 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R))))))), .C⟩ := fun _ _ _ _ => rfl
theorem meet_126_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_126_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_126_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 11 ⟨cons true (cons false (cons false (cons true (cons true (cons true (cons true (rep (v0 + 2) [false, false] (L)))))))), cons true (R), .C⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (R)))))))))))), .A⟩ := fun _ _ _ => rfl

/-- Rule 126 (first used at step 249355875): `L (00)^(v0+2)  A>  0 1 0 1^2 (10)^(v1+4) 1^2 (00)^(v2+2) R` reaches `L (00)^(v0)  A>  0 1 0^3 1^2 0^4 1 (01)^(v1+2) 1 0^2 1^2 (00)^(v2+1) R`, the next left turn. -/
theorem meet_126 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (4 * v1 + 36) ⟨rep (v0 + 2) [false, false] (L), cons false (cons true (cons false (cons true (cons true (rep (v1 + 4) [true, false] (cons true (cons true (rep (v2 + 2) [false, false] (R))))))))), .A⟩ = some ⟨rep (v0) [false, false] (L), cons false (cons true (cons false (cons false (cons false (cons true (cons true (cons false (cons false (cons false (cons false (cons true (rep (v1 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R))))))))))))))))))), .A⟩ := by
  have hn : 6 + (0 + ((v1 + 3) * 2 + (9 + (0 + ((v1 + 2) * 2 + (11)))))) = 4 * v1 + 36 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_126_p0 _ _ _) (steps_seq trans (meet_126_p1 _ _ _) (steps_seq trans (cross_r trans meet_126_p2 (v1 + 3) _ _) (steps_seq trans (meet_126_p3 _ _ _ _) (steps_seq trans (meet_126_p4 _ _ _) (steps_seq trans (cross_l trans meet_126_p5 (v1 + 2) _ _) (meet_126_p6 _ _ _))))))))

theorem meet_127_p0 : ∀ v1 v2 : Nat, ∀ L R : Tape, steps 23 ⟨cons true (rep (v1 + 2) [true, true] (L)), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (rep (v2 + 2) [false, false] (R)))))))))), .A⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R))))))))))))))), .C⟩ := fun _ _ _ _ => rfl
theorem meet_127_p1 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_127_p2 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 127 (first used at step 249356173): `L (11)^(v0+2) 0^2 (11)^(v1+2) 1  A>  1 (10)^3 1^2 (00)^(v2+2) R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+1) 1 0^4 1 0 1^2 0^2 1^2 (00)^(v2+1) R`, the next left turn. -/
theorem meet_127 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 28) ⟨cons true (rep (v1 + 2) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (L))))), cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (rep (v2 + 2) [false, false] (R)))))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false (cons true (cons true (rep (v2 + 1) [false, false] (R))))))))))))))))))), .A⟩ := by
  have hn : 23 + ((v1 + 1) * 2 + (3)) = 2 * v1 + 28 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_127_p0 _ _ _ _) (steps_seq trans (cross_l trans meet_127_p1 (v1 + 1) _ _) (meet_127_p2 _ _ _))))

theorem meet_128_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 4) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 4) [true, false] (R)) = rep (v2 + 4) [false, true] (cons false (R)) from
    rep_rotate (v2 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_128_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_128_p2 : ∀ v3 : Nat, ∀ L R : Tape, steps 3 ⟨L, cons false (cons true (rep (v3 + 4) [true, false] (R))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons false (rep (v3 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_128_p3 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v3 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v3 + 3) [false, true] (cons false (R)), .A⟩ := fun v3 L R => by
  simp only [steps_zero, show cons false (rep (v3 + 3) [true, false] (R)) = rep (v3 + 3) [false, true] (cons false (R)) from
    rep_rotate (v3 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_128_p4 : ∀ v3 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v3 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v3 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_128_p5 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v3 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v3 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v3 L R => by
  simp only [steps_zero, show cons true (rep (v3 + 2) [true, true] (L)) = rep (v3 + 2) [true, true] (cons true (L)) from
    rep_rotate (v3 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_128_p6 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_128_p7 : ∀ L R : Tape, steps 3 ⟨cons true (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons false (cons false (cons true (R)))), .D⟩ := fun _ _ => rfl
theorem meet_128_p8 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 4) [true, true] (L)), R, .D⟩ = some ⟨rep (v2 + 4) [true, true] (cons true (L)), R, .D⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 4) [true, true] (L)) = rep (v2 + 4) [true, true] (cons true (L)) from
    rep_rotate (v2 + 4) [true] [true, true] [true, true] rfl (L)]
theorem meet_128_p9 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_128_p10 : ∀ v1 : Nat, ∀ L R : Tape, steps 5 ⟨cons true (cons false (cons true (rep (v1 + 2) [true, true] (L)))), cons true (R), .D⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons true (cons false (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_128_p11 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 128 (first used at step 249390132): `L (00)^(v0+2) 0 (11)^(v1+2) 1 0  A>  0 (10)^(v2+4) 1 (10)^(v3+4) 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^2 1 0 (10)^(v2+4) 0^2 1 (01)^(v3+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_128 (v0 v1 v2 v3 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 4 * v3 + 51) ⟨cons false (cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L))))), cons false (rep (v2 + 4) [true, false] (cons true (rep (v3 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons true (cons false (rep (v2 + 4) [true, false] (cons false (cons false (cons true (rep (v3 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))), .A⟩ := by
  have hn : 0 + ((v2 + 4) * 2 + (3 + (0 + ((v3 + 3) * 2 + (9 + (0 + ((v3 + 2) * 2 + (3 + (0 + ((v2 + 4) * 2 + (5 + ((v1 + 1) * 2 + (3))))))))))))) = 2 * v1 + 4 * v2 + 4 * v3 + 51 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_128_p0 _ _ _) (steps_seq trans (cross_r trans meet_128_p1 (v2 + 4) _ _) (steps_seq trans (meet_128_p2 _ _ _) (steps_seq trans (meet_128_p3 _ _ _) (steps_seq trans (cross_r trans meet_128_p1 (v3 + 3) _ _) (steps_seq trans (meet_128_p4 _ _ _) (steps_seq trans (meet_128_p5 _ _ _) (steps_seq trans (cross_l trans meet_128_p6 (v3 + 2) _ _) (steps_seq trans (meet_128_p7 _ _) (steps_seq trans (meet_128_p8 _ _ _) (steps_seq trans (cross_l trans meet_128_p9 (v2 + 4) _ _) (steps_seq trans (meet_128_p10 _ _ _) (steps_seq trans (cross_l trans meet_128_p6 (v1 + 1) _ _) (meet_128_p11 _ _ _)))))))))))))))

theorem meet_129_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 4) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 4) [true, false] (R)) = rep (v2 + 4) [false, true] (cons false (R)) from
    rep_rotate (v2 + 4) [false] [true, false] [false, true] rfl (R)]
theorem meet_129_p1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_129_p2 : ∀ v3 : Nat, ∀ L R : Tape, steps 3 ⟨L, cons false (cons true (rep (v3 + 4) [true, false] (R))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons false (rep (v3 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_129_p3 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v3 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v3 + 3) [false, true] (cons false (R)), .A⟩ := fun v3 L R => by
  simp only [steps_zero, show cons false (rep (v3 + 3) [true, false] (R)) = rep (v3 + 3) [false, true] (cons false (R)) from
    rep_rotate (v3 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_129_p4 : ∀ v3 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v3 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v3 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_129_p5 : ∀ v3 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v3 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v3 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v3 L R => by
  simp only [steps_zero, show cons true (rep (v3 + 2) [true, true] (L)) = rep (v3 + 2) [true, true] (cons true (L)) from
    rep_rotate (v3 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_129_p6 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_129_p7 : ∀ L R : Tape, steps 3 ⟨cons true (cons false (cons true (L))), cons true (R), .C⟩ = some ⟨L, cons true (cons false (cons false (cons true (R)))), .D⟩ := fun _ _ => rfl
theorem meet_129_p8 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 4) [true, true] (L)), R, .D⟩ = some ⟨rep (v2 + 4) [true, true] (cons true (L)), R, .D⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 4) [true, true] (L)) = rep (v2 + 4) [true, true] (cons true (L)) from
    rep_rotate (v2 + 4) [true] [true, true] [true, true] rfl (L)]
theorem meet_129_p9 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
theorem meet_129_p10 : ∀ v1 : Nat, ∀ L R : Tape, steps 5 ⟨cons true (cons false (cons true (rep (v1 + 2) [true, true] (L)))), cons true (R), .D⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons true (cons false (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_129_p11 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 129 (first used at step 251361864): `L (11)^(v0+2) 0^2 (11)^(v1+2) 1 0  A>  0 (10)^(v2+4) 1 (10)^(v3+4) 1^2 0^2 R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+1) 1 0^2 1 0 (10)^(v2+4) 0^2 1 (01)^(v3+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_129 (v0 v1 v2 v3 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 4 * v3 + 51) ⟨cons false (cons true (rep (v1 + 2) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (L)))))), cons false (rep (v2 + 4) [true, false] (cons true (rep (v3 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons true (cons false (rep (v2 + 4) [true, false] (cons false (cons false (cons true (rep (v3 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R)))))))))))))))))))), .A⟩ := by
  have hn : 0 + ((v2 + 4) * 2 + (3 + (0 + ((v3 + 3) * 2 + (9 + (0 + ((v3 + 2) * 2 + (3 + (0 + ((v2 + 4) * 2 + (5 + ((v1 + 1) * 2 + (3))))))))))))) = 2 * v1 + 4 * v2 + 4 * v3 + 51 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_129_p0 _ _ _) (steps_seq trans (cross_r trans meet_129_p1 (v2 + 4) _ _) (steps_seq trans (meet_129_p2 _ _ _) (steps_seq trans (meet_129_p3 _ _ _) (steps_seq trans (cross_r trans meet_129_p1 (v3 + 3) _ _) (steps_seq trans (meet_129_p4 _ _ _) (steps_seq trans (meet_129_p5 _ _ _) (steps_seq trans (cross_l trans meet_129_p6 (v3 + 2) _ _) (steps_seq trans (meet_129_p7 _ _) (steps_seq trans (meet_129_p8 _ _ _) (steps_seq trans (cross_l trans meet_129_p9 (v2 + 4) _ _) (steps_seq trans (meet_129_p10 _ _ _) (steps_seq trans (cross_l trans meet_129_p6 (v1 + 1) _ _) (meet_129_p11 _ _ _)))))))))))))))

theorem meet_130_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_130_p1 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_130_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_130_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_130_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_130_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_130_p6 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_130_p7 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (rep (v0 + 2) [false, false] (L)), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 130 (first used at step 251362119): `L (00)^(v0+2) 0 (11)^(v1+2) 1  A>  1 (10)^(v2+4) 1^2 0^2 R` reaches `L (00)^(v0+1)  A>  0 1 0 1 (01)^(v1+1) 1 0^4 1 (01)^(v2+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_130 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 32) ⟨cons true (rep (v1 + 2) [true, true] (cons false (rep (v0 + 2) [false, false] (L)))), cons true (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))), .A⟩ = some ⟨rep (v0 + 1) [false, false] (L), cons false (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (6 + ((v1 + 1) * 2 + (3)))))))) = 2 * v1 + 4 * v2 + 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_130_p0 _ _ _) (steps_seq trans (meet_130_p1 _ _ _) (steps_seq trans (cross_r trans meet_130_p2 (v2 + 3) _ _) (steps_seq trans (meet_130_p3 _ _ _) (steps_seq trans (meet_130_p4 _ _ _) (steps_seq trans (cross_l trans meet_130_p5 (v2 + 2) _ _) (steps_seq trans (meet_130_p6 _ _ _) (steps_seq trans (cross_l trans meet_130_p5 (v1 + 1) _ _) (meet_130_p7 _ _ _))))))))))

theorem meet_131_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_131_p1 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_131_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_131_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_131_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_131_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_131_p6 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_131_p7 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 131 (first used at step 129656870494797): `L (11)^(v0+2) 0^2 (11)^(v1+2) 1  A>  1 (10)^(v2+4) 1^2 0^2 R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+1) 1 0^4 1 (01)^(v2+2) 1 0^2 1^2 R`, the next left turn. -/
theorem meet_131 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 32) ⟨cons true (rep (v1 + 2) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (L))))), cons true (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons false (R)))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (R))))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (6 + ((v1 + 1) * 2 + (3)))))))) = 2 * v1 + 4 * v2 + 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_131_p0 _ _ _) (steps_seq trans (meet_131_p1 _ _ _) (steps_seq trans (cross_r trans meet_131_p2 (v2 + 3) _ _) (steps_seq trans (meet_131_p3 _ _ _) (steps_seq trans (meet_131_p4 _ _ _) (steps_seq trans (cross_l trans meet_131_p5 (v2 + 2) _ _) (steps_seq trans (meet_131_p6 _ _ _) (steps_seq trans (cross_l trans meet_131_p5 (v1 + 1) _ _) (meet_131_p7 _ _ _))))))))))

theorem meet_132_p0 : ∀ v1 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v1 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v1 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_132_p1 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v1 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v1 + 3) [false, true] (cons false (R)), .A⟩ := fun v1 L R => by
  simp only [steps_zero, show cons false (rep (v1 + 3) [true, false] (R)) = rep (v1 + 3) [false, true] (cons false (R)) from
    rep_rotate (v1 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_132_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_132_p3 : ∀ v1 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v1 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v1 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_132_p4 : ∀ v1 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v1 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v1 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v1 L R => by
  simp only [steps_zero, show cons true (rep (v1 + 2) [true, true] (L)) = rep (v1 + 2) [true, true] (cons true (L)) from
    rep_rotate (v1 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_132_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_132_p6 : ∀ v0 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v0 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v0 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_132_p7 : ∀ R : Tape, steps 3 ⟨blank, cons true (R), .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (R)))), .A⟩ := fun _ => rfl

/-- Rule 132 (first used at step 1215921292691386717): `0^inf (11)^(v0+2) 1  A>  1 (10)^(v1+4) 1^2 0^3 R` reaches `0^inf  A>  0 1 0 1 (01)^(v0+1) 1 0^4 1 (01)^(v1+2) 1 0^2 1^2 0 R`, the next left turn. -/
theorem meet_132 (v0 v1 : Nat) (R : Tape) :
    steps (2 * v0 + 4 * v1 + 32) ⟨cons true (rep (v0 + 2) [true, true] (blank)), cons true (rep (v1 + 4) [true, false] (cons true (cons true (cons false (cons false (cons false (R))))))), .A⟩ = some ⟨blank, cons false (cons true (cons false (cons true (rep (v0 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v1 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (cons false (R)))))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v1 + 3) * 2 + (9 + (0 + ((v1 + 2) * 2 + (6 + ((v0 + 1) * 2 + (3)))))))) = 2 * v0 + 4 * v1 + 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_132_p0 _ _ _) (steps_seq trans (meet_132_p1 _ _ _) (steps_seq trans (cross_r trans meet_132_p2 (v1 + 3) _ _) (steps_seq trans (meet_132_p3 _ _ _) (steps_seq trans (meet_132_p4 _ _ _) (steps_seq trans (cross_l trans meet_132_p5 (v1 + 2) _ _) (steps_seq trans (meet_132_p6 _ _ _) (steps_seq trans (cross_l trans meet_132_p5 (v0 + 1) _ _) (meet_132_p7 _))))))))))

theorem meet_133_p0 : ∀ v2 : Nat, ∀ L R : Tape, steps 2 ⟨L, cons true (rep (v2 + 4) [true, false] (R)), .A⟩ = some ⟨cons false (cons false (L)), cons false (rep (v2 + 3) [true, false] (R)), .A⟩ := fun _ _ _ => rfl
theorem meet_133_p1 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨L, cons false (rep (v2 + 3) [true, false] (R)), .A⟩ = some ⟨L, rep (v2 + 3) [false, true] (cons false (R)), .A⟩ := fun v2 L R => by
  simp only [steps_zero, show cons false (rep (v2 + 3) [true, false] (R)) = rep (v2 + 3) [false, true] (cons false (R)) from
    rep_rotate (v2 + 3) [false] [true, false] [false, true] rfl (R)]
theorem meet_133_p2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .A⟩ = some ⟨app [] (app [true, true] L), R, .A⟩ := fun _ _ => rfl
theorem meet_133_p3 : ∀ v2 : Nat, ∀ L R : Tape, steps 9 ⟨rep (v2 + 3) [true, true] (L), cons false (cons true (cons true (cons false (cons false (R))))), .A⟩ = some ⟨cons true (rep (v2 + 2) [true, true] (L)), cons true (cons true (cons false (cons false (cons true (cons true (R)))))), .C⟩ := fun _ _ _ => rfl
theorem meet_133_p4 : ∀ v2 : Nat, ∀ L R : Tape, steps 0 ⟨cons true (rep (v2 + 2) [true, true] (L)), R, .C⟩ = some ⟨rep (v2 + 2) [true, true] (cons true (L)), R, .C⟩ := fun v2 L R => by
  simp only [steps_zero, show cons true (rep (v2 + 2) [true, true] (L)) = rep (v2 + 2) [true, true] (cons true (L)) from
    rep_rotate (v2 + 2) [true] [true, true] [true, true] rfl (L)]
theorem meet_133_p5 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := fun _ _ => rfl
theorem meet_133_p6 : ∀ v1 : Nat, ∀ L R : Tape, steps 6 ⟨cons true (cons false (cons false (cons true (rep (v1 + 2) [true, true] (L))))), cons true (R), .C⟩ = some ⟨rep (v1 + 1) [true, true] (L), cons true (cons true (cons false (cons false (cons false (cons false (cons true (R))))))), .C⟩ := fun _ _ _ => rfl
theorem meet_133_p7 : ∀ v0 : Nat, ∀ L R : Tape, steps 3 ⟨cons false (cons false (rep (v0 + 2) [true, true] (L))), cons true (R), .C⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (R)))), .A⟩ := fun _ _ _ => rfl

/-- Rule 133 (first used at step 807381751191081536928801060388575): `L (11)^(v0+2) 0^2 (11)^(v1+2) 1  A>  1 (10)^(v2+4) 1^2 0^3 R` reaches `L (11)^(v0+1) 1  A>  1^2 0 1 (01)^(v1+1) 1 0^4 1 (01)^(v2+2) 1 0^2 1^2 0 R`, the next left turn. -/
theorem meet_133 (v0 v1 v2 : Nat) (L R : Tape) :
    steps (2 * v1 + 4 * v2 + 32) ⟨cons true (rep (v1 + 2) [true, true] (cons false (cons false (rep (v0 + 2) [true, true] (L))))), cons true (rep (v2 + 4) [true, false] (cons true (cons true (cons false (cons false (cons false (R))))))), .A⟩ = some ⟨cons true (rep (v0 + 1) [true, true] (L)), cons true (cons true (cons false (cons true (rep (v1 + 1) [false, true] (cons true (cons false (cons false (cons false (cons false (cons true (rep (v2 + 2) [false, true] (cons true (cons false (cons false (cons true (cons true (cons false (R)))))))))))))))))), .A⟩ := by
  have hn : 2 + (0 + ((v2 + 3) * 2 + (9 + (0 + ((v2 + 2) * 2 + (6 + ((v1 + 1) * 2 + (3)))))))) = 2 * v1 + 4 * v2 + 32 := by omega
  exact steps_congr trans hn ((steps_seq trans (meet_133_p0 _ _ _) (steps_seq trans (meet_133_p1 _ _ _) (steps_seq trans (cross_r trans meet_133_p2 (v2 + 3) _ _) (steps_seq trans (meet_133_p3 _ _ _) (steps_seq trans (meet_133_p4 _ _ _) (steps_seq trans (cross_l trans meet_133_p5 (v2 + 2) _ _) (steps_seq trans (meet_133_p6 _ _ _) (steps_seq trans (cross_l trans meet_133_p5 (v1 + 1) _ _) (meet_133_p7 _ _ _))))))))))

end H154944
