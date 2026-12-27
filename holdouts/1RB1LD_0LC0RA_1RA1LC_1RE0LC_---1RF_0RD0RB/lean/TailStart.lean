import TailClosed

/-! Shortly after step 300000 the regular tail has more than 90 copies, and up to then there is no short end: checked by running the
machine. -/

namespace H726.Tail

open TM

def W.go : Nat → W → Option W
  | 0, w => some w
  | n + 1, w => match w.step with | some w' => W.go n w' | none => none

theorem W.go_steps (Y : Tape) : ∀ {n : Nat} {w w' : W}, W.go n w = some w' → steps n (w.cfg Y) = some (w'.cfg Y)
  | 0, w, w', h => by cases h; rfl
  | n + 1, w, w', h => by
    simp only [W.go] at h
    split at h
    · rename_i v hv
      exact steps_congr trans (Nat.add_comm 1 n) (steps_seq trans (steps_succ_of_step trans 0 (W.step_cfg Y hv)) (W.go_steps Y h))
    · cases h

/-- The word of a row. -/
def encW : List Nat → List Bool
  | [] => []
  | r :: rs => List.replicate r true ++ false :: encW rs

theorem enc_encW : ∀ (rs : List Nat), enc rs = app (encW rs) blank
  | [] => rfl
  | r :: rs => by
    show rep r [true] (cons false (enc rs)) = _
    rw [encW, ← app_app, app_cons, enc_encW rs]
    induction r with
    | zero => rfl
    | succ r ih => rw [rep_succ, ih, List.replicate_succ]; rfl

/-- The run lengths of a word (`k`: ones read already). -/
def runsOf : Nat → List Bool → List Nat
  | k, [] => if k = 0 then [] else [k]
  | k, true :: w => runsOf (k + 1) w
  | k, false :: w => k :: runsOf 0 w

/-- Equal up to blank cells at the end. -/
def same : List Bool → List Bool → Bool
  | [], w => w.all (! ·)
  | v, [] => v.all (! ·)
  | a :: v, b :: w => a == b && same v w

theorem same_app : ∀ (v w : List Bool), same v w = true → app v blank = app w blank
  | [], w, h => by simp only [same] at h; exact (app_falses w h).symm
  | a :: v, [], h => by simp only [same] at h; exact app_falses (a :: v) h
  | a :: v, b :: w, h => by
    simp only [same, Bool.and_eq_true, beq_iff_eq] at h
    rw [app_cons, app_cons, h.1, same_app v w h.2]

/-- The head is in state C on `x`, with a 0 right of it, and the row right of it ends with `n` runs of length 1. -/
def W.row (n : Nat) (w : W) : Bool :=
  match w.st, w.r with
  | .C, x :: false :: r =>
    let ls := runsOf 0 (x :: w.l)
    let qs := (runsOf 0 r).filter (· != 0)
    let R := qs.take (qs.length - n)
    same (x :: w.l) (encW ls) && same r (encW (R ++ ones n)) && R.all fun q => decide (1 ≤ q)
  | _, _ => false

theorem W.row_cfg {n : Nat} {w : W} (h : w.row n = true) : ∃ ls R, (∀ r ∈ R, 1 ≤ r) ∧ w.cfg blank = CC ls (R ++ ones n) := by
  obtain ⟨l, r, st⟩ := w
  unfold W.row at h
  split at h
  · rename_i x r h1 h2
    simp only at h1 h2
    subst h1 h2
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    refine ⟨runsOf 0 (x :: l), _, h.2, ?_⟩
    have e1 := same_app _ _ h.1.1
    have e2 := same_app _ _ h.1.2
    rw [← enc_encW] at e1 e2
    simp only [CC, ← e1, ← e2]; rfl
  · cases h

/-- The situation at step 300000. -/
def w300000 : Option W := W.go 300000 ⟨List.replicate 5000 false, [], .A⟩

/-- Number of steps from step 300000 to the start of the argument. -/
def lead : Nat := 389

def startOk : Bool := match w300000 with
  | none => false
  | some w => match W.run lead w with
    | none => false
    | some w => w.row N0

theorem start_checked : startOk = true := by native_decide

theorem start : ∃ T, Holds T ALL [] 0 := by
  have h := start_checked
  unfold startOk at h
  split at h
  · cases h
  · rename_i w e
    split at h
    · cases h
    · rename_i w' e'
      have h1 := W.go_steps blank e
      rw [show W.cfg ⟨List.replicate 5000 false, [], .A⟩ blank = init by
        show Cfg.mk (app (List.replicate 5000 false) blank) blank St.A = Cfg.mk blank blank St.A
        rw [app_falses _ (List.all_eq_true.2 fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl)]] at h1
      obtain ⟨t, h2, h3⟩ := W.run_leads blank e' 300000 ⟨Nat.le_refl _, h1, fun m d h h' => by omega⟩
      obtain ⟨ls, R, h4, h5⟩ := W.row_cfg h
      rw [h5] at h3
      exact ⟨t, holds_root (Nat.le_refl _) h3 h4 (Nat.le_refl _)⟩

end H726.Tail
