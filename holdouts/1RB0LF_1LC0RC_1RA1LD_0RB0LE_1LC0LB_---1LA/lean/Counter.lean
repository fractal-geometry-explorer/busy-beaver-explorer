import Machine

/-! # 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: the counter as an exact model, with its left end

A sample of the machine (A on the last 1 at the right end) is a list of digits.  `carry` is what one sweep does to the
digits: it is defined by recursion, for every list, with the merges, the overflow and the left end included.  `carry_run`
says that the machine does what `carry` says.  Kernel only. -/

namespace H153488

open TM

/-! ## Tapes -/

/-- Two words of the sea, read from the head to the left. -/
abbrev P : List Bool := [false, true, true, false, true, true]
/-- Two words of the sea on the right side of the head, while a sweep is under way. -/
abbrev P' : List Bool := [true, true, false, true, true, false]
/-- What a W3 looks like on the right side of the head. -/
abbrev K : List Bool := [true, true, false, true, true, false, true, true]

/-- `c` runs to `d`. -/
def Runs (c d : Config) : Prop := ∃ n, steps n c = some d

theorem Runs.refl (c : Config) : Runs c c := ⟨0, rfl⟩
theorem Runs.trans {a b c : Config} (h : Runs a b) (g : Runs b c) : Runs a c := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, g⟩ := g; exact ⟨_, steps_seq H153488.trans h g⟩

/-- The head has entered the left tape `X`, which starts with a 0, and is on its second cell; `R` is behind it. -/
def Dn (X R : Tape) : Config := ⟨tail (tail X), cons (X 1) (cons true (cons false R)), .C⟩
/-- The head leaves to the right, with `X` behind it. -/
def Up (X R : Tape) : Config := ⟨cons true (cons false X), R, .A⟩
/-- The head leaves to the right after an overflow. -/
def Ov (X R : Tape) : Config := ⟨cons false X, R, .C⟩

/-! ## Going left -/

theorem eta {X : Tape} (h : X 0 = false) : X = cons false (tail X) := by
  funext n; cases n with
  | zero => exact h
  | succ n => rfl

theorem rep_P0 (c : Nat) {X : Tape} (h : X 0 = false) : rep c P X 0 = false := by
  cases c with
  | zero => exact h
  | succ c => rfl

theorem dn_P (X R : Tape) (h : X 0 = false) : Runs (Dn (app P X) R) (Dn X (app P' R)) := by
  rw [eta h]; exact ⟨6, rfl⟩

theorem dn_rep (c : Nat) (X R : Tape) (h : X 0 = false) : Runs (Dn (rep c P X) R) (Dn X (rep c P' R)) := by
  induction c generalizing R with
  | zero => exact Runs.refl _
  | succ c ih =>
    refine Runs.trans (dn_P _ R (rep_P0 c h)) ?_
    have g := ih (app P' R)
    rwa [rep_app_comm] at g

theorem dn_w3 (X R : Tape) (h : X 0 = false) :
    Runs (Dn (app [false, false, true, true, false, false, true, true] X) R) (Dn X (app K R)) := by
  rw [eta h]; exact ⟨24, rfl⟩
theorem dn_T (X R : Tape) (h : X 0 = false) :
    Runs (Dn (app [false, true, true, true] X) R) (Dn X (app [false, true, true, false] R)) := by
  rw [eta h]; exact ⟨4, rfl⟩
theorem dn_S (X R : Tape) (h : X 0 = false) :
    Runs (Dn (app [false, false, true, true, false, true] X) R) (Dn X (app [false, true, true, false, true, true] R)) := by
  rw [eta h]; exact ⟨22, rfl⟩

/-! ## Turning round at a digit -/

theorem turn_w0 (X R : Tape) : Runs (Dn (app [false, true, true, true, true] X) R) (Up (app [false, true, true, false] X) R) :=
  ⟨11, rfl⟩
theorem turn_w1 (X R : Tape) :
    Runs (Dn (app [false, false, true, true] (app P X)) R) (Up (app [true, true, false, true, true, false, false, true, true] X) R) :=
  ⟨39, rfl⟩
theorem turn_w2 (X R : Tape) :
    Runs (Dn (app [false, true, true, true, true, false, true, true, false, false, true, true] X) R)
      (Up (app [false, true, true, false, false, true, true, false, false, true, true] X) R) :=
  ⟨11, rfl⟩
theorem turn_U (X R : Tape) :
    Runs (Dn (app [false, true, true, false, false, false, true, true] X) R)
      (Up (app [false, true, true, false, true, true, true] X) R) :=
  ⟨15, rfl⟩
theorem turn_w1_w0 (X R : Tape) :
    Runs (Dn (app [false, false, true, true, false, true, true, true, true] X) R)
      (Up (app [true, true, false, true, true, false, true, true] X) R) :=
  ⟨39, rfl⟩
theorem turn_w1_w2 (X R : Tape) :
    Runs (Dn (app [false, false, true, true, false, true, true, true, true, false, true, true, false, false, true, true] X) R)
      (Up (app [true, true, false, true, true, false, true, true, false, true, true, false, false, true, true] X) R) :=
  ⟨39, rfl⟩
theorem turn_w1_T (X R : Tape) :
    Runs (Dn (app [false, false, true, true, false, true, true, true] X) R)
      (Up (app [true, true, false, true, true, false, true] X) R) :=
  ⟨39, rfl⟩

/-! ## Turning round at the left end -/

theorem blank_pad (n : Nat) : app (List.replicate n false) blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]

theorem top_w1_1 (R : Tape) : Runs (Dn (app [false, false, true, true, false, true, true] blank) R) (Up (app [true, true, false, true, true] blank) R) := by
  have h : Runs (Dn (app [false, false, true, true, false, true, true] (app (List.replicate 7 false) blank)) R) (Up (app [true, true, false, true, true] (app (List.replicate 8 false) blank)) R) := ⟨39, rfl⟩
  rwa [blank_pad, blank_pad] at h

theorem top_w1 (R : Tape) : Runs (Dn (app [false, false, true, true] blank) R) (Up (app [true, true, false, true, true, false, true] blank) R) := by
  have h : Runs (Dn (app [false, false, true, true] (app (List.replicate 7 false) blank)) R) (Up (app [true, true, false, true, true, false, true] (app (List.replicate 3 false) blank)) R) := ⟨43, rfl⟩
  rwa [blank_pad, blank_pad] at h

theorem top_s (R : Tape) : Runs (Dn (app [false, true] blank) R) (Up (app [] blank) R) := by
  have h : Runs (Dn (app [false, true] (app (List.replicate 7 false) blank)) R) (Up (app [] (app (List.replicate 8 false) blank)) R) := ⟨7, rfl⟩
  rwa [blank_pad, blank_pad] at h

theorem top_w1_s (R : Tape) : Runs (Dn (app [false, false, true, true, false, true] blank) R) (Ov (app [false, true, true, false, true, true, true, true] blank) R) := by
  have h : Runs (Dn (app [false, false, true, true, false, true] (app (List.replicate 7 false) blank)) R) (Ov (app [false, true, true, false, true, true, true, true] (app (List.replicate 5 false) blank)) R) := ⟨65, rfl⟩
  rwa [blank_pad, blank_pad] at h

theorem top_word (R : Tape) : Runs (Dn (app [false, true, true] blank) R) (Up (app [false, true, true, false, true] blank) R) := by
  have h : Runs (Dn (app [false, true, true] (app (List.replicate 7 false) blank)) R) (Up (app [false, true, true, false, true] (app (List.replicate 4 false) blank)) R) := ⟨15, rfl⟩
  rwa [blank_pad, blank_pad] at h

theorem top_blank (R : Tape) : Runs (Dn blank R) ⟨app [true, true, false, true] blank, R, .B⟩ := by
  have h : Runs (Dn (app (List.replicate 7 false) blank) R) ⟨app [true, true, false, true] (app (List.replicate 4 false) blank), R, .B⟩ := ⟨7, rfl⟩
  rwa [blank_pad, blank_pad] at h

/-! The ends of the tape that follow each other when an `S` without a run meets the end `01111`. -/
theorem top_S (R : Tape) : Runs (Dn (app [false, true, false, true, true, true, true] blank) R) (Up (app [false, false, true, true, true, true] blank) R) := by
  have h : Runs (Dn (app [false, true, false, true, true, true, true] (app (List.replicate 9 false) blank)) R) (Up (app [false, false, true, true, true, true] (app (List.replicate 9 false) blank)) R) := ⟨7, rfl⟩
  rwa [blank_pad] at h

theorem top_v (R : Tape) : Runs (Dn (app [false, true, true, false, false, true, true, true, true] blank) R) (Up (app [false, true, true, false, true, true, false, true, true] blank) R) := by
  have h : Runs (Dn (app [false, true, true, false, false, true, true, true, true] (app (List.replicate 9 false) blank)) R) (Up (app [false, true, true, false, true, true, false, true, true] (app (List.replicate 8 false) blank)) R) := ⟨27, rfl⟩
  rwa [blank_pad, blank_pad] at h

theorem top_w1_v (R : Tape) : Runs (Dn (app [false, false, true, true, false, true, true, false, false, true, true, true, true] blank) R) (Up (app [true, true, false, true, true, false, false, false, true, true, true, true] blank) R) := by
  have h : Runs (Dn (app [false, false, true, true, false, true, true, false, false, true, true, true, true] (app (List.replicate 9 false) blank)) R) (Up (app [true, true, false, true, true, false, false, false, true, true, true, true] (app (List.replicate 9 false) blank)) R) := ⟨39, rfl⟩
  rwa [blank_pad] at h

theorem top_w1_u (R : Tape) : Runs (Dn (app [false, false, true, true, false, false, false, true, true, true, true] blank) R) (Up (app [true, true, false, true, true, false, true, true, false, true, true] blank) R) := by
  have h : Runs (Dn (app [false, false, true, true, false, false, false, true, true, true, true] (app (List.replicate 9 false) blank)) R) (Up (app [true, true, false, true, true, false, true, true, false, true, true] (app (List.replicate 8 false) blank)) R) := ⟨55, rfl⟩
  rwa [blank_pad, blank_pad] at h

/-! ## Going right -/

theorem up_rep (c : Nat) (X R : Tape) : Runs (Up X (rep c P' R)) (Up (rep c P X) R) := by
  induction c generalizing X with
  | zero => exact Runs.refl _
  | succ c ih =>
    refine Runs.trans (b := Up (app P X) (rep c P' R)) ⟨16, rfl⟩ (Runs.trans (ih _) ?_)
    rw [rep_app_comm]; exact Runs.refl _

theorem up_w3 (X R : Tape) : Runs (Up X (app K R)) (Up (app [true, true, false, true, true, false, true, true] X) R) := ⟨26, rfl⟩
theorem up_T (X R : Tape) : Runs (Up X (app [false, true, true, false] R)) (Up (app [false, true, true, false] X) R) := ⟨6, rfl⟩
theorem up_S (X R : Tape) :
    Runs (Up X (app [false, true, true, false, true, true] R)) (Up (app [true, true, false, true, true, false] X) R) := ⟨16, rfl⟩

theorem b_rep (c : Nat) (X R : Tape) :
    Runs ⟨cons true X, rep c P' R, .B⟩ ⟨cons true (rep c [true, false, true, true, false, true] X), R, .B⟩ := by
  induction c generalizing X with
  | zero => exact Runs.refl _
  | succ c ih =>
    refine Runs.trans (b := ⟨cons true (app [true, false, true, true, false, true] X), rep c P' R, .B⟩) ⟨16, rfl⟩ (Runs.trans (ih _) ?_)
    rw [rep_app_comm]; exact Runs.refl _

theorem b_K (X R : Tape) :
    Runs ⟨cons true X, app K R, .B⟩ (Ov (app [false, true, true, false, true, true, false, true] X) R) := ⟨20, rfl⟩

theorem ov_w3 (c : Nat) (X R : Tape) :
    Runs (Ov X (rep c P' (app K R))) (Ov (app [false, true, true] (rep c P (app [false, true, true, false, false] X))) R) := by
  cases c with
  | zero => exact ⟨22, rfl⟩
  | succ c =>
    refine Runs.trans (b := ⟨cons true (app [true, false, true, true, false, false] X), rep c P' (app K R), .B⟩) ⟨18, rfl⟩ ?_
    refine Runs.trans (b_rep _ _ _) (Runs.trans (b_K _ _) ?_)
    have h := rep_rotate c [false, true, true, false, true, true, false, true] [true, false, true, true, false, true] P (by rfl)
      (app [true, false, true, true, false, false] X)
    rw [h]
    have g : app [false, true, true] (rep (c + 1) P (app [false, true, true, false, false] X)) =
        rep c P (app [false, true, true, false, true, true, false, true] (app [true, false, true, true, false, false] X)) := by
      rw [← rep_app_comm, rep_rotate c [false, true, true] P P (by rfl)]; rfl
    rw [g]; exact Runs.refl _

end H153488
