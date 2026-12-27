import OddRuns

/-!
# No halt while the head stays away from the right end

From step `2 * 10^8` on, every configuration of the run is in the closed set of `OddRuns.lean` until the head comes near the
right end of the tape (an exit).  So a halt needs such a visit first.  Checked by compiled evaluation (`native_decide`).
-/

namespace H130302

open TM TM.DfaPair

theorem odd_checked : oddCert = true := by native_decide

/-- If the machine halts from blank tape, then at some step after `2 * 10^8` it is at an exit of the set: the right half tape
is the last block `1^10`, or at most three runs in front of it. -/
theorem halts_needs_right_end (h : HaltsFromBlank) :
    ∃ m c, 200000000 ≤ m ∧ steps m init = some c ∧
      Exit leftAuto rightAuto (memT oddTable leftAuto rightAuto num) exit c :=
  runX_exit (by intro s; cases s <;> simp) odd_checked h

#print axioms halts_needs_right_end

/-- The number of blocks of 1s in a half tape (nearest cell first). -/
def blocks : List Bool → Nat
  | [] => 0
  | true :: w => (if w.headD false then 0 else 1) + blocks w
  | false :: w => blocks w

theorem blocks_checked : blocksOk = true := by native_decide

theorem right_ok : rightAuto.ok = true := (runX_ok odd_checked).2

theorem blocks_spec (q : Nat) (hq : q < rightAuto.n) (b : Bool) : stepOk q b = true := by
  have h := blocks_checked
  simp only [blocksOk, Bool.and_eq_true] at h
  have h2 := allBelow_spec h.2 q hq
  simp only [Bool.and_eq_true] at h2
  cases b
  · exact h2.1
  · exact h2.2

theorem first_zero : first 0 = 0 := by
  have h := blocks_checked
  simp only [blocksOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem nb_zero : nb 0 = 0 := by
  have h := blocks_checked
  simp only [blocksOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- The first cell of a half tape is the one its state records, when it records one. -/
theorem first_spec : ∀ w : List Bool, first (rightAuto.cls w) ≠ 2 → first (rightAuto.cls w) = (w.headD false).toNat
  | [], _ => by simp [Dfa.cls, first_zero]
  | b :: w, h => by
    have h1 := blocks_spec _ (cls_lt right_ok w) b
    simp only [stepOk, Bool.and_eq_true] at h1
    replace h1 := h1.1.1
    simp only [Dfa.cls] at h ⊢
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 h
    · simpa using h1

/-- A half tape has at most as many blocks as its state allows. -/
theorem blocks_le : ∀ w : List Bool, nb (rightAuto.cls w) < 255 → blocks w ≤ nb (rightAuto.cls w)
  | [], _ => by simp [blocks, Dfa.cls, nb_zero]
  | b :: w, h => by
    have h2 := blocks_spec _ (cls_lt right_ok w) b
    simp only [stepOk, Bool.and_eq_true] at h2
    replace h2 := h2.1.2
    simp only [Dfa.cls] at h ⊢
    simp only [h, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at h2
    obtain ⟨⟨h3, h4⟩, h5⟩ := h2
    have ih := blocks_le w h3
    have hf := first_spec w h4
    cases b <;> cases hw : w.headD false <;> simp_all [blocks] <;> omega

/-- If the machine halts from blank tape, then at some step after `2 * 10^8` at most two blocks of 1s lie right of the head
cell: the head has come to the last block `1^10` of the tape. -/
theorem halts_needs_few_blocks (h : HaltsFromBlank) :
    ∃ m c, 200000000 ≤ m ∧ steps m init = some c ∧ ∃ w, tail c.r = app w blank ∧ blocks w ≤ 2 := by
  obtain ⟨m, c, hm, hc, ql, qr, _, ⟨w, hw, hq⟩, _, he⟩ := halts_needs_right_end h
  refine ⟨m, c, hm, hc, w, hw, ?_⟩
  have h3 := blocks_spec qr (hq ▸ cls_lt right_ok w) false
  simp only [stepOk, Bool.and_eq_true] at h3
  replace h3 := h3.2
  simp only [exit] at he
  simp only [he, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h3
  have := blocks_le w (by rw [hq]; omega)
  rw [hq] at this
  omega

#print axioms halts_needs_few_blocks

end H130302
