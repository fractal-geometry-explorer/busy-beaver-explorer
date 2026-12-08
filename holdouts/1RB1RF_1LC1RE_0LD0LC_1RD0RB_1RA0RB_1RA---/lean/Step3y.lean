import Step3x
set_option linter.unusedSimpArgs false

/-! # Non-halting reduced to the two exceptions

`J3` (the cascade invariant `J2` with the fuel bound `F1c`) holds at the start and is kept by every step of the
closed-form map outside the exceptions `Xe = Xc ∨ Xc3`. Under `J3`, a lost race needs the exception `Xc`. So the
machine halts from blank tape only if its orbit reaches `Xc` or `Xc3`. -/

namespace H65140
open TM

/-- **One step of `xstep`** keeps `J3` outside the exceptions. -/
theorem J3_xstep (c c' : AC) (hJ : J3 c) (hX : ¬ Xe c) (h : xstep c = some c') : J3 c' := by
  have hl : ¬ lost c := J2_notlost hJ.1 (fun h => hX (Or.inl h))
  obtain ⟨W, a, G⟩ := c
  obtain ⟨hW, ha, hG⟩ := J2_inv hJ.1
  simp only at hW ha hG
  simp only [lost, not_or, not_and, Nat.not_le] at hl
  obtain ⟨hl1, hl2, hl3⟩ := hl
  rcases W with _ | ⟨x, _ | ⟨y, V⟩⟩
  · simp [xstep] at h
  · simp [xstep] at h
  simp only [xstep] at h
  by_cases h1 : x = 1 ∧ V = []
  · -- the anomaly with a one-unit counter
    rw [if_pos h1] at h
    obtain ⟨rfl, rfl⟩ := h1
    by_cases h2 : y % 2 = 0 ∧ 2 ≤ y ∧ a = 1
    · rw [if_pos h2] at h
      obtain ⟨hy0, hy2, rfl⟩ := h2
      have h0 : nmis G + 2 * nz G ≤ 1 := by have := hl2 rfl rfl; omega
      have hok := okS_rl G
      have hfl := flat_rl G
      obtain ⟨g1, -, -⟩ := xanu_inv _ _ h
      obtain ⟨W', a', G'⟩ := c'
      have rows := xanu_rows h hok (by rw [hfl]; exact h0)
      rw [hfl] at rows
      obtain ⟨rfl, rfl, r1, r2, r3, r4, r5, -, r7, r8⟩ := rows
      obtain ⟨w0, w1, w2, w3, w4⟩ := wordX ((y - 2) / 2)
      rw [show 2 * ((y - 2) / 2) + 2 = y by omega] at w0 w1
      exact J3_anu hJ h0 g1 w4 w0 (by rw [w1, w2]) (by rw [w1, w3]) r1 r2 r3 r4 r5 r7 r8
    · rw [if_neg h2] at h; cases h
  rw [if_neg h1] at h
  by_cases hx : x % 2 = 0 ∧ 2 ≤ x ∧ 1 ≤ y ∧ 1 ≤ a
  · -- the anomaly inside the word
    rw [if_pos hx] at h
    cases h
    exact J3_inner hJ.1 ⟨hx.1, hx.2.1⟩ hx.2.2.2
  rw [if_neg hx] at h
  by_cases hws : wshape (x :: y :: V) = true ∧ a = 1
  · rw [if_pos hws] at h
    obtain ⟨hw, rfl⟩ := hws
    have hWg := goodW_of_wshape hW hw
    have hc3 := hl3 rfl
    unfold hcoll at hc3
    cases e : lead2 G with
    | mk t R =>
      rw [e] at h hc3
      cases R with
      | nil => cases h
      | cons hh G0 =>
        simp only at h hc3
        by_cases hh1 : hh ≤ 1
        · rw [if_pos hh1] at h
          have hs := nmis_lead2 G
          rw [e] at hs
          have h00 : nmis G0 ≤ 1 := by
            have h01 : nmis (hh :: G0) ≤ 1 + 1 := by simp only at hs; rw [← hs]; exact hG
            exact nmis_le_of_cons (k := 1) h01 (by omega)
          have hz : (match zs (rl G0) with | some (u, _) => hz (t % 2) hh (u % 2) (u / 2) | none => false) = false := by
            simp only [hh1, decide_true, Bool.true_and] at hc3
            revert hc3; split <;> simp_all
          obtain ⟨c'', e', g1, -, -⟩ := xc_total_inv (t / 2) (t % 2) hh (phi (phi (x :: y :: V))) (rl G0)
            (Nat.mod_lt _ (by decide)) hh1 (okS_rl G0) (by rw [flat_rl]; exact h00) (goodW_phi (goodW_phi hWg)) hz
          rw [e'] at h; cases h
          exact J3_xc hJ hX hWg hw e hh1 e' g1
        · rw [if_neg hh1] at h; cases h
  · rw [if_neg hws] at h; cases h

/-- **One step of the closed-form map** keeps `J3` outside the exceptions. -/
theorem J3_step (c c' : AC) (hJ : J3 c) (hX : ¬ Xe c) (h : bstep c = some c') : J3 c' := by
  have hXc : ¬ Xc c := fun h => hX (Or.inl h)
  unfold bstep at h
  cases e : astep c with
  | some c1 =>
    rw [e] at h
    have hc : c1 = c' := Option.some.inj h
    rw [← hc]
    exact ⟨J2_astep c c1 hJ.1 hXc e, F1c_astep c c1 hJ.1 hJ.2 hXc e⟩
  | none =>
    rw [e] at h; exact J3_xstep c c' hJ hX h

theorem J3_start : J3 start := by
  refine ⟨⟨⟨by decide, rfl, by decide⟩, Nat.le_refl 1, by decide, ?_, fun h => by simp [start, ev] at h⟩, ?_⟩
  · simp [start, Jg, mres, mres2, wn, bw, lowv, psum]
  · intro h; simp [start, mres] at h

theorem J3_brun : ∀ (k : Nat) (c0 c : AC), J3 c0 → (∀ j c', j < k → brun j c0 = some c' → ¬ Xe c') →
    brun k c0 = some c → J3 c
  | 0, c0, c, hJ, _, h => by cases h; exact hJ
  | k + 1, c0, c, hJ, hno, h => by
    simp only [brun] at h
    cases e : bstep c0 with
    | none => rw [e] at h; cases h
    | some c1 =>
      rw [e] at h
      simp only [Option.bind_some] at h
      have hJ1 := J3_step c0 c1 hJ (hno 0 c0 (by omega) rfl) e
      refine J3_brun k c1 c hJ1 (fun j c' hj hr => hno (j + 1) c' (by omega) ?_) h
      simp only [brun, e, Option.bind_some]; exact hr

/-- **Halting needs an exception**: if the orbit of the closed-form map from the first Q configuration never meets
`Xc` or `Xc3`, the machine never halts from blank tape. -/
theorem not_halts_of_no_exception (h : ∀ k c, brun k start = some c → ¬ Xe c) : ¬ HaltsFromBlank := by
  apply not_halts_of_races
  intro k c hk
  have hJ := J3_brun k start c J3_start (fun j c' _ hr => h j c' hr) hk
  exact J2_notlost hJ.1 (fun hx => h k c hk (Or.inl hx))

end H65140
