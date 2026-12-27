import Arith.First

/-! # Exact moves with an unknown rest of the queue, and `v` by fast doubling -/

namespace H97509

/-- the state with more blocks behind the known ones -/
def PS.more (t : PS) (U : List Nat) : PS := { t with L := t.L ++ U }

theorem pstepU_more {u : Nat × Nat} {t t' : PS} (U : List Nat) (h : pstepU u t = some t') : pstepU u (t.more U) = some (t'.more U) := by
  obtain ⟨m, j, L, segs, e, lo, hi, ps⟩ := t
  unfold pstepU at h ⊢
  simp only [PS.more] at h ⊢
  split at h
  · rename_i c; simp only [c, ↓reduceIte]; cases h; rfl
  rename_i c; simp only [c, ↓reduceIte]
  split at h
  · rename_i c; simp only [c, ↓reduceIte]
    split at h
    · rename_i c; simp only [c, ↓reduceIte]; cases h; rfl
    · cases h
  rename_i c; simp only [c, ↓reduceIte]
  split at h
  · cases h
  rename_i c; simp only [c, ↓reduceIte]
  cases L with
  | nil => cases h
  | cons a L =>
    simp only [List.cons_append] at h ⊢
    split at h
    · rename_i c; simp only [c, ↓reduceIte]; cases h; rfl
    rename_i c; simp only [c, ↓reduceIte]
    split at h
    · rename_i c; simp only [c, ↓reduceIte]; cases h; rfl
    rename_i c; simp only [c, ↓reduceIte]
    split at h
    · rename_i c; simp only [c, ↓reduceIte]; cases h; rfl
    rename_i c; simp only [c, ↓reduceIte]
    split at h
    · rename_i c; simp only [c, ↓reduceIte]; cases h; rfl
    · cases h

/-- `n` moves; `u = (v m, v (m+1))` -/
def pgo : Nat → Nat × Nat → PS → Option PS
  | 0, _, t => some t
  | n+1, u, t => match pstepU u t with
    | none => none
    | some t' => if t'.m = t.m then pgo n u t' else if t'.m = t.m + 1 then pgo n (u.2, u.2 + u.1 + 2) t' else none

theorem pgo_sound (H : PstepSound) (U : List Nat) : ∀ {n : Nat} {t t' : PS} {s : Nums}, pgo n (vp t.m) t = some t' → Match (t.more U) s →
    ∃ s', Rounds s s' ∧ Match (t'.more U) s'
  | 0, t, t', s, h, M => by cases h; exact ⟨s, .refl _, M⟩
  | n+1, t, t', s, h, M => by
    unfold pgo at h
    split at h
    · cases h
    rename_i t1 h1
    have h2 := pstepU_more U h1
    rw [show vp t.m = vp (t.more U).m from rfl, pstepU_eq] at h2
    obtain ⟨s1, r1, M1⟩ := H _ _ _ h2 M
    have h3 : pgo n (vp t1.m) t1 = some t' := by
      split at h
      · rename_i e; rw [e]; exact h
      split at h
      · rename_i e; rw [e]; exact h
      · cases h
    obtain ⟨s2, r2, M2⟩ := pgo_sound H U h3 M1
    exact ⟨s2, r1.trans r2, M2⟩

/-- `(v m, v (m+1))` by fast doubling -/
def vfast (m : Nat) : Nat × Nat := let u := Nat.fastFibAux (m+3); (u.1 - 2, u.2 - 2)

theorem vfast_eq (m : Nat) : vfast m = vp m := by
  have h : Nat.fastFibAux (m+3) = (Nat.fib (m+3), Nat.fib (m+3+1)) := Nat.fastFibAux_eq _
  unfold vfast
  rw [h, vp_eq, ← v_fib, show m+3+1 = m+1+3 by omega, ← v_fib]
  rfl

end H97509
