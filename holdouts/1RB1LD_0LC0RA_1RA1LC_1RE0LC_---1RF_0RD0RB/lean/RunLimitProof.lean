import RunLimit
import WallProof

/-! From step 300000 on, as long as the regular stretch at the right end has not run out, there are never 22 ones in a row on
the tape when the machine is in state C, and never 41 at any time.
The closed set is computed and checked by compiled evaluation (`native_decide`). Written by `py/run_limit_lean.py`. -/

namespace H726.RunLimit

open TM TM.DfaPair

theorem cert_checked : cert = true := by native_decide

/-- An exit is a short end in the sense of `WallProof.lean`. -/
theorem exit_short {c : Config} (h : Exit leftAuto rightAuto (memT table leftAuto rightAuto num) exit c) : ShortEnd c := by
  have H := cert_checked
  obtain ⟨ql, qr, hl, hr, hm, he⟩ := h
  have ⟨hL, hR⟩ := runX_ok H
  have hA := runX_also H
  simp only [also, Bool.and_eq_true] at hA
  refine ⟨?_, ?_⟩
  · have hq : rank qr < 13 := by
      simp only [exit, Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.1
    obtain ⟨w, h1, h2⟩ := length_le hR hA.1.1 hr hq
    exact ⟨w, h1, by omega⟩
  · rintro ⟨e, hmem, h1, h2, ⟨t, h3⟩, h4⟩
    have h5 := List.all_eq_true.1 hA.1.2 e hmem
    rw [h3] at hl
    obtain ⟨p, hp⟩ := hl.drop hL
    have h6 := allBelow_spec h5 p (hp.lt hL)
    have h7 : ql = leftAuto.go p e.far := hl.unique hL (hp.go e.far)
    have h8 : qr = rightAuto.cls e.near := hr.unique hR ⟨e.near, h4, rfl⟩
    rw [← h7, ← h8, ← h1, ← h2, hm, he] at h6
    cases h6

theorem in_set {n : Nat} {c : Config} (hn : 300000 ≤ n) (h : steps n init = some c) :
    (∃ m d, 300000 ≤ m ∧ m < n ∧ steps m init = some d ∧ ShortEnd d) ∨ Inv leftAuto rightAuto (memT table leftAuto rightAuto num) c := by
  have hqs : ∀ s : St, s ∈ [St.A, .B, .C, .D, .E, .F] := by intro s; cases s <;> simp
  rcases runX_inv hqs cert_checked hn h with ⟨m, d, h1, h2, h3, h4⟩ | hi
  · exact .inl ⟨m, d, h1, h2, h3, exit_short h4⟩
  · exact .inr hi

/-- After step 300000: either the regular stretch has run out before, or in state C there are no 22 ones in a row on the tape. -/
theorem runs_below_22 {n : Nat} {c : Config} (hn : 300000 ≤ n) (h : steps n init = some c) (hC : c.st = .C) :
    (∃ m d, 300000 ≤ m ∧ m < n ∧ steps m init = some d ∧ ShortEnd d) ∨ ¬ LongRun 22 c := by
  refine (in_set hn h).imp_right fun hi => ?_
  have ⟨hL, hR⟩ := runX_ok cert_checked
  have hA := runX_also cert_checked
  simp only [also, Bool.and_eq_true] at hA
  exact no_long_run hL hR hA.2.1 (by simp [hC]) hi

/-- The same at any time, with 41 in place of 22: a run being read and a run being written can touch at the head. -/
theorem runs_below_41 {n : Nat} {c : Config} (hn : 300000 ≤ n) (h : steps n init = some c) :
    (∃ m d, 300000 ≤ m ∧ m < n ∧ steps m init = some d ∧ ShortEnd d) ∨ ¬ LongRun 41 c := by
  refine (in_set hn h).imp_right fun hi => ?_
  have ⟨hL, hR⟩ := runX_ok cert_checked
  have hA := runX_also cert_checked
  simp only [also, Bool.and_eq_true] at hA
  exact no_long_run hL hR hA.2.2 (by cases c.st <;> simp) hi

#print axioms runs_below_22
#print axioms runs_below_41

end H726.RunLimit
