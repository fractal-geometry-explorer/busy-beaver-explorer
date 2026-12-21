import CollatzLHard.Return

/-!
# Appendix A: the `1/√n` tail

* `PhiN q = L q + b (1 − xi q)`: it drops by at least one at every step at level `0` (by the return drift of `L` when
  `U` is large, by the absorption potential `xi` when `U` is small) and does not increase on average during an
  excursion.  This is the draft's "the expected number of excursions until absorption is `O(1 + U₀)`".
* `PhiT M k q`: with `M ≈ √n` and `k` steps left, `min(k, (1 + c_k) PhiN + Exc)` below level `M` and `k` from there
  on.  `PhiT_drift`: it pays for every step until absorption.  Each excursion costs `O(M)` below level `M`, plus `k`
  with probability `1/M` of reaching `M`, so `O(√n)`; this is the draft's truncated-excursion count.
* `tail`: **`Pr(τ ≥ n) ≤ C (1 + p + U₀)/√n`** from any start `(p, z)`, by Markov's inequality
  `n Pr(τ ≥ n) ≤ E min(τ, n)`.
-/

namespace Collatz.Chain

open Finset

/-- `C₀ + 1`. -/
noncomputable def C1 : ℝ := 28804

/-- The size of the bounded set at level `0`: `U ≤ B`. -/
noncomputable def Bd : ℝ := C1 / (1 - ρ)

/-- `|Z| ≤ N₀` on the bounded set. -/
noncomputable def N0 : ℕ := ⌈Bd ^ 2⌉₊

/-- The weight of the absorption potential. -/
noncomputable def bw : ℝ := C1 * 64 ^ N0

theorem bw_pos : 0 < bw := by unfold bw C1; positivity

/-- **The excursion-count potential.** -/
noncomputable def PhiN (q : ℕ × ℤ) : ℝ := L q + bw * (1 - xi q)

theorem PhiN_nonneg (q : ℕ × ℤ) : 0 ≤ PhiN q := by
  unfold PhiN; have := L_nonneg q; have := xi_le_one q; have := bw_pos; nlinarith

theorem PhiN_le (q : ℕ × ℤ) : PhiN q ≤ U q + 2 * q.1 + (28801 + bw) := by
  unfold PhiN; have := L_le q; have := xi_nonneg q; have := bw_pos; nlinarith

theorem Pv_PhiN (q : ℕ × ℤ) : Pv PhiN q = Pv L q + bw * (1 - Pv xi q) := by unfold Pv PhiN; ring

theorem PhiN_drift_pos (p : ℕ) (Z : ℤ) (hp : p ≠ 0) : Pv PhiN (p, Z) ≤ PhiN (p, Z) := by
  rw [Pv_PhiN]
  have h1 := L_drift_pos p Z hp
  have h2 := xi_drift (p, Z) (by simp [hp])
  have := xi_nonneg (p, Z); have := bw_pos
  unfold PhiN; nlinarith

theorem U_zero_sq (Z : ℤ) : U (0, Z) ^ 2 = |(Z : ℝ)| := by
  unfold U; simp only [pow_zero, div_one]; exact Real.sq_sqrt (abs_nonneg _)

theorem PhiN_drift_zero (Z : ℤ) (hZ : Z ≠ 0) : 1 + Pv PhiN (0, Z) ≤ PhiN (0, Z) := by
  rw [Pv_PhiN]
  have h1 := L_level0 Z
  have h2 := xi_drift (0, Z) (by simp [hZ])
  have hx := xi_nonneg (0, Z)
  have hb := bw_pos
  have hρ := ρ_lt_one
  have hρ0 := ρ_pos
  have hU := U_nonneg (0, Z)
  unfold PhiN; rw [L_zero]
  by_cases hB : Bd < U (0, Z)
  · have : C1 < (1 - ρ) * U (0, Z) := by
      have := mul_lt_mul_of_pos_left hB (show 0 < 1 - ρ by linarith)
      unfold Bd at this; rwa [mul_div_cancel₀ _ (by linarith)] at this
    unfold C1 at this; nlinarith
  · push Not at hB
    have hN : Z.natAbs ≤ N0 := by
      have h3 : |(Z : ℝ)| ≤ Bd ^ 2 := by rw [← U_zero_sq]; exact pow_le_pow_left₀ hU hB 2
      have h4 : (Z.natAbs : ℝ) ≤ N0 := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact h3.trans (Nat.le_ceil _)
      exact_mod_cast h4
    have hs := xi_small N0 Z hN
    have hbx : C1 ≤ bw * xi (0, Z) := by
      unfold bw
      have : (64 : ℝ) ^ N0 * (1 / 64) ^ N0 = 1 := by rw [← mul_pow]; norm_num
      have h64 : (0 : ℝ) < 64 ^ N0 := by positivity
      unfold C1; nlinarith
    unfold C1 at hbx; nlinarith

/-! ## The time potential -/

theorem cstep_fst_le (q : ℕ × ℤ) (x : Bool) : (cstep q x).1 ≤ q.1 + 1 := by
  unfold cstep; split_ifs
  · simp_all [Tie]
  · simp only; cases x <;> cases zo q.2 <;> simp <;> omega

/-- The cost of one excursion. -/
noncomputable def cc (M k : ℕ) : ℝ := G M 1 + 3 + k / M

theorem cc_nonneg (M k : ℕ) : 0 ≤ cc M k := by unfold cc; have := G_nonneg M 1; positivity

theorem cc_mono (M k : ℕ) : cc M k ≤ cc M (k + 1) := by
  unfold cc; have : (k : ℝ) / M ≤ ((k + 1 : ℕ) : ℝ) / M := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _); push_cast; linarith
  linarith

noncomputable def Psi (M k : ℕ) (q : ℕ × ℤ) : ℝ := (1 + cc M k) * PhiN q + Exc M k q

/-- **The time potential.** -/
noncomputable def PhiT (M k : ℕ) (q : ℕ × ℤ) : ℝ := if M ≤ q.1 then k else min k (Psi M k q)

theorem PhiT_le (M k : ℕ) (q : ℕ × ℤ) : PhiT M k q ≤ k := by
  unfold PhiT; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem Psi_nonneg (M k : ℕ) (q : ℕ × ℤ) : 0 ≤ Psi M k q := by
  unfold Psi; have := PhiN_nonneg q; have := cc_nonneg M k; have := Exc_nonneg M k q; positivity

theorem PhiT_nonneg (M k : ℕ) (q : ℕ × ℤ) : 0 ≤ PhiT M k q := by
  unfold PhiT; split_ifs
  · positivity
  · exact le_min (Nat.cast_nonneg _) (Psi_nonneg M k q)

theorem PhiT_le_Psi (M k : ℕ) (hM : 0 < M) (q : ℕ × ℤ) (hq : q.1 ≤ M) : PhiT M k q ≤ Psi M k q := by
  unfold PhiT; split_ifs with h
  · have hqM : q.1 = M := le_antisymm hq h
    have : (k : ℝ) ≤ Exc M k q := by
      unfold Exc; rw [hqM]
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      rw [mul_div_cancel_right₀ _ hM'.ne']
      have := G_nonneg M M; have : (0 : ℝ) ≤ H M q.2 := Nat.cast_nonneg _
      linarith
    have := PhiN_nonneg q; have := cc_nonneg M k
    unfold Psi; nlinarith
  · exact min_le_right _ _

theorem Exc_level01 (M k : ℕ) (q : ℕ × ℤ) (hq : q.1 ≤ 1) : Exc M k q ≤ cc M k := by
  obtain ⟨p, Z⟩ := q
  simp only at hq
  interval_cases p
  · rw [Exc_zero]; exact cc_nonneg M k
  · unfold Exc cc
    have : (H 1 Z : ℝ) ≤ 2 := by
      have := H_le 1 Z; rw [d_one] at this; exact_mod_cast (show H 1 Z ≤ 2 by omega)
    simp only [Nat.cast_one, mul_one]; linarith

/-- **The time potential pays for every step until absorption.** -/
theorem PhiT_drift (M k : ℕ) (hM : 0 < M) (q : ℕ × ℤ) (hq : q ≠ (0, 0)) :
    1 + Pv (PhiT M k) q ≤ PhiT M (k + 1) q := by
  obtain ⟨p, Z⟩ := q
  have hle : Pv (PhiT M k) (p, Z) ≤ k := by
    unfold Pv; have := PhiT_le M k (cstep (p, Z) false); have := PhiT_le M k (cstep (p, Z) true); linarith
  by_cases hpM : M ≤ p
  · have e : PhiT M (k + 1) (p, Z) = ((k + 1 : ℕ) : ℝ) := if_pos hpM
    rw [e]; push_cast; linarith
  · push Not at hpM
    have hsucc : Pv (PhiT M k) (p, Z) ≤ Pv (Psi M k) (p, Z) := by
      unfold Pv
      have a1 := PhiT_le_Psi M k hM (cstep (p, Z) false) (by have := cstep_fst_le (p, Z) false; simp at this; omega)
      have a2 := PhiT_le_Psi M k hM (cstep (p, Z) true) (by have := cstep_fst_le (p, Z) true; simp at this; omega)
      linarith
    have hmain : 1 + Pv (Psi M k) (p, Z) ≤ Psi M (k + 1) (p, Z) := by
      have hPv : Pv (Psi M k) (p, Z) = (1 + cc M k) * Pv PhiN (p, Z) + Pv (Exc M k) (p, Z) := by
        unfold Pv Psi; ring
      rw [hPv]
      have hcm := cc_mono M k
      have hc0 := cc_nonneg M k
      have hN0 := PhiN_nonneg (p, Z)
      by_cases hp : p = 0
      · subst hp
        have hZ : Z ≠ 0 := by intro h; exact hq (by simp [h])
        have h1 := PhiN_drift_zero Z hZ
        have h2 : Pv (Exc M k) (0, Z) ≤ cc M k := by
          unfold Pv
          have b1 := Exc_level01 M k (cstep (0, Z) false) (by have := cstep_fst_le (0, Z) false; simpa using this)
          have b2 := Exc_level01 M k (cstep (0, Z) true) (by have := cstep_fst_le (0, Z) true; simpa using this)
          linarith
        unfold Psi; rw [Exc_zero]
        nlinarith
      · have h1 := PhiN_drift_pos p Z hp
        have h2 := Exc_drift M k p Z hp (by omega)
        unfold Psi
        have : (1 + cc M k) * Pv PhiN (p, Z) ≤ (1 + cc M (k + 1)) * PhiN (p, Z) := by
          calc (1 + cc M k) * Pv PhiN (p, Z) ≤ (1 + cc M k) * PhiN (p, Z) :=
                mul_le_mul_of_nonneg_left h1 (by linarith)
            _ ≤ (1 + cc M (k + 1)) * PhiN (p, Z) := mul_le_mul_of_nonneg_right (by linarith) hN0
        linarith
    have e : PhiT M (k + 1) (p, Z) = min ((k + 1 : ℕ) : ℝ) (Psi M (k + 1) (p, Z)) :=
      if_neg (show ¬ M ≤ p by omega)
    rw [e]
    apply le_min
    · push_cast; linarith
    · linarith

/-- **The truncated absorption time**, `E min(τ, k) ≤ PhiT`. -/
theorem cost_le_PhiT (M : ℕ) (hM : 0 < M) :
    ∀ k s, Cost stepSt Abs (fun _ => 1) k s ≤ PhiT M k s.q := by
  apply cost_le (step := stepSt) (A := Abs) (fun _ => 1) (fun k s => PhiT M k s.q)
    (fun k s => PhiT_nonneg M k s.q)
  intro k s hs
  have hq : s.q ≠ (0, 0) := by
    intro h; apply hs; simp only [St.q, Prod.mk.injEq] at h; exact h
  have := PhiT_drift M k hM s.q hq
  have e := avg_xbit s (PhiT M k)
  unfold Pv at this
  linarith

/-! ## The tail -/

theorem sqrt_le_ceil (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt n ≤ ⌈Real.sqrt n⌉₊ ∧ (⌈Real.sqrt n⌉₊ : ℝ) ≤ 2 * Real.sqrt n ∧ 0 < ⌈Real.sqrt n⌉₊ := by
  have h1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  refine ⟨Nat.le_ceil _, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ)); linarith
  · exact Nat.ceil_pos.mpr (by linarith)

/-- **The tail of the absorption time.** -/
theorem tail (n : ℕ) (hn : 1 ≤ n) (q : ℕ × ℤ) (o : Bool) :
    Ex stepSt n (alive (A := Abs)) ⟨q.1, q.2, o⟩ ≤
      43 * (U q + 3 * q.1 + (28802 + bw)) / Real.sqrt n := by
  obtain ⟨hM1, hM2, hM⟩ := sqrt_le_ceil n hn
  set M := ⌈Real.sqrt n⌉₊
  set r := Real.sqrt n
  have hr1 : 1 ≤ r := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hrr : r * r = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hmk := markov_alive (step := stepSt) (A := Abs) abs_closed n ⟨q.1, q.2, o⟩
  have hc := cost_le_PhiT M hM n ⟨q.1, q.2, o⟩
  have hsq : (⟨q.1, q.2, o⟩ : St).q = q := rfl
  rw [hsq] at hc
  have hPhiN := PhiN_le q
  have hU := U_nonneg q
  have hb := bw_pos
  have hp0 : (0 : ℝ) ≤ q.1 := Nat.cast_nonneg _
  -- the bound on the time potential
  have hT : PhiT M n q ≤ 43 * r * (U q + 3 * q.1 + (28802 + bw)) := by
    unfold PhiT
    split_ifs with hpM
    · have : (M : ℝ) ≤ q.1 := by exact_mod_cast hpM
      nlinarith
    · refine (min_le_right _ _).trans ?_
      have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
      have hG1 := G_le M 1
      have hGp := G_le M q.1
      have hH : (H q.1 q.2 : ℝ) ≤ 2 * q.1 + 1 := by
        have := H_le q.1 q.2; have := d_le_two_mul q.1
        exact_mod_cast (show H q.1 q.2 ≤ 2 * q.1 + 1 by omega)
      have hnM : (n : ℝ) / M ≤ r := by
        rw [div_le_iff₀ hMpos]; nlinarith
      have hnpM : (n : ℝ) * q.1 / M ≤ r * q.1 := by
        rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hnM hp0
      have hcc : cc M n ≤ 42 * r := by
        unfold cc; push_cast at hG1; nlinarith
      unfold Psi Exc
      have hN0 := PhiN_nonneg q
      have : (1 + cc M n) * PhiN q ≤ 43 * r * (U q + 2 * q.1 + (28801 + bw)) := by
        have : 1 + cc M n ≤ 43 * r := by linarith
        calc (1 + cc M n) * PhiN q ≤ 43 * r * PhiN q := mul_le_mul_of_nonneg_right this hN0
          _ ≤ 43 * r * (U q + 2 * q.1 + (28801 + bw)) :=
            mul_le_mul_of_nonneg_left hPhiN (by positivity)
      have hGp' : G M q.1 ≤ 2 * q.1 * (16 * r + 3) := by
        calc G M q.1 ≤ 2 * q.1 * (8 * M + 3) := hGp
          _ ≤ 2 * q.1 * (16 * r + 3) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      nlinarith
  have hfin : (n : ℝ) * Ex stepSt n (alive (A := Abs)) ⟨q.1, q.2, o⟩ ≤
      43 * r * (U q + 3 * q.1 + (28802 + bw)) := hmk.trans (hc.trans hT)
  rw [le_div_iff₀ (by linarith)]
  rw [← hrr] at hfin
  have hr0 : 0 < r := by linarith
  have : r * (r * Ex stepSt n (alive (A := Abs)) ⟨q.1, q.2, o⟩) ≤ r * (43 * (U q + 3 * q.1 + (28802 + bw))) := by
    nlinarith
  have := le_of_mul_le_mul_left this hr0
  linarith

end Collatz.Chain
