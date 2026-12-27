import StartSteps

/-! # No halt in the first 5 · 10³⁶ steps, for the three machines on this table

`thm/StartSteps.lean` with the clean tapes of all widths up to 2⁴⁵ (`native_decide`, 26 minutes on four cores).  Hops of up
to 1000 cells are allowed (500 is not enough for all widths below 2⁴⁵), so this sweep starts at width 1024; `sweep_36` covers the widths before. -/

namespace BB6
open BB6.Sym

/-- `start_no_halt_of` with a second sweep, from width L ≤ 2³⁶ on, that allows longer hops. -/
theorem start_no_halt_of_sweep {J L H par d N : Nat} (h : sweepAll J L H par d = true) (hJ : 400 ≤ J ∧ 10 + J ≤ L ∧ L ≤ 2 ^ 36)
    (hN : 520 ^ 3 + 8 * J * N < (H - 9 - J) ^ 3) {s : St} (hs : s = .A ∨ s = .B ∨ s = .C) :
    steps N ⟨blank, blank, s⟩ ≠ none := by
  intro hT
  obtain ⟨a, ha⟩ := reach_firstWidth hs
  have hw : firstWidth s % 2 = 0 ∧ 512 ≤ firstWidth s ∧ firstWidth s ≤ 520 := by rcases hs with rfl | rfl | rfl <;> decide
  obtain ⟨k, V, h1, h1', -, h2, h3⟩ := hop_chain (J := 400) (Γ := 512) (H := L) (by decide)
    (fun W e g l => sweepAll_sound (by decide) sweep_36 W e g (Nat.lt_of_lt_of_le l hJ.2.2)) _ _ (Nat.le_refl _) hw.1 hw.2.1
  obtain ⟨m, W', h4, -, -, h5, h6⟩ := hop_chain hJ.2.1 (sweepAll_sound (by omega) h) _ V (Nat.le_refl _) h1' h1
  obtain ⟨hle, -⟩ := steps_none_split hT (steps_seq ha (steps_seq h2 h5))
  have h7 : (H - 9 - J) ^ 3 ≤ (W' - 9 - J) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h8 : (firstWidth s - 9 - 400) ^ 3 ≤ 520 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h9 : (V - 9 - J) ^ 3 ≤ (V - 9 - 400) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h10 : 8 * 400 * k ≤ 8 * J * k := Nat.mul_le_mul_right _ (by omega)
  have h11 : 8 * J * (k + m) ≤ 8 * J * N := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add] at h11
  omega

theorem sweep_45 : sweepAll 1000 1024 (2 ^ 45) 8 40 = true := by native_decide

/-- **No halt in the first 5 · 10³⁶ steps** from blank tape in the states A, B and C. -/
theorem start_no_halt_far {s : St} (hs : s = .A ∨ s = .B ∨ s = .C) : steps (5 * 10 ^ 36) ⟨blank, blank, s⟩ ≠ none :=
  start_no_halt_of_sweep sweep_45 (by decide) (by decide) hs

theorem m1_no_halt_far : stepsT m1 (5 * 10 ^ 36) ⟨blank, blank, .A⟩ ≠ none := m1_no_halt_of (start_no_halt_far (.inr (.inr rfl)))

theorem m2_no_halt_far : stepsT m2 (5 * 10 ^ 36) ⟨blank, blank, .A⟩ ≠ none := m2_no_halt_of (start_no_halt_far (.inr (.inl rfl)))

#print axioms m1_no_halt_far
#print axioms m2_no_halt_far

end BB6
