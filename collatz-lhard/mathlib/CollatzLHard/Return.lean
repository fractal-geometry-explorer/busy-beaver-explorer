import CollatzLHard.Potential

/-!
# Appendix A: the displacement at a return, and absorption

* `L q = θ^p U + Γ(p) + θ^p H_p(Z)` with `θ = 9/10`, `Γ(p) = K(1 − λ^p)`, `λ = 19/20`, `K = 28800`.  `L_drift_pos`:
  during an excursion (`p ≥ 1`) the mean of `L` does not increase; at level `0`, `L = U`.  `L_level0`: one step from
  level `0` gives mean `L ≤ ρ U + C₀`.  Together: the draft's "`E U_σ ≤ ρ U_0 + C₀`" for the displacement at the next
  return, as a potential (the factor `θ^p` is the discount `E ∏ A ≤ θ^p` of a product of multipliers over at least `p`
  steps, and `Γ` absorbs the additive terms, which is where the draft's occupation bound enters).
* `xi q = 4^(−ℓ(q))`, with `ℓ(q)` the length of a shortest bit string leading to absorption.  `xi_drift`: off the
  absorbing state the mean of `xi` after one step is at least twice `xi`.  `xi_small`: at level `0` with `|Z| ≤ N`,
  `xi ≥ 64^(−N)`, from explicit absorbing paths (the draft's mod-8 table, in the chain's terms): `Z` even halves in one
  step; `Z ≡ 3 mod 4` gives `(3Z − 1)/4` in two; `Z ≡ 1 mod 4` gives `−(3Z + 1)/4` in two; `Z = 1` is absorbed in three.
-/

namespace Collatz.Chain

open Finset

/-! ## Numerical constants -/

/-- `ρ = (√(1/2) + √(3/2))/2`, the mean multiplier. -/
noncomputable def ρ : ℝ := (Real.sqrt (1 / 2) + Real.sqrt (3 / 2)) / 2

theorem ρ_lt_one : ρ < 1 := rho_lt_one

theorem ρ_pos : 0 < ρ := by unfold ρ; positivity

theorem sqrt_half_lt : Real.sqrt (1 / 2) < 0.7072 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
theorem sqrt_three_half_lt : Real.sqrt (3 / 2) < 1.2248 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `θ = 9/10` satisfies `θ/√2 + √(3/2)/θ ≤ 2`. -/
theorem theta_ineq : (81 / 100 : ℝ) * Real.sqrt (1 / 2) + Real.sqrt (3 / 2) ≤ 2 * (9 / 10) := by
  have := sqrt_half_lt; have := sqrt_three_half_lt; nlinarith

/-- `Γ(p) = K(1 − λ^p)`. -/
noncomputable def Γ (p : ℕ) : ℝ := 28800 * (1 - (19 / 20 : ℝ) ^ p)

theorem Γ_nonneg (p : ℕ) : 0 ≤ Γ p := by
  unfold Γ; have : (19 / 20 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith

theorem Γ_le (p : ℕ) : Γ p ≤ 28800 := by
  unfold Γ; have : 0 ≤ (19 / 20 : ℝ) ^ p := by positivity
  linarith

theorem Γ_lap (n : ℕ) : Γ n + Γ (n + 2) = 2 * Γ (n + 1) - 28800 * (19 / 20 : ℝ) ^ n * (1 / 400) := by
  unfold Γ; ring

/-- `(19/20)^n ≥ (9/10)^n (1 + n/18)`. -/
theorem lam_pow_ge (n : ℕ) : (9 / 10 : ℝ) ^ n * (1 + n / 18) ≤ (19 / 20 : ℝ) ^ n := by
  have h1 : 1 + (n : ℝ) * (1 / 18) ≤ (1 + 1 / 18) ^ n := one_add_mul_le_pow (by norm_num) n
  have e : (19 / 20 : ℝ) ^ n = (9 / 10) ^ n * (1 + 1 / 18) ^ n := by rw [← mul_pow]; norm_num
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-- The additive terms of a jump are paid by `Γ`. -/
theorem Γ_pays (n : ℕ) :
    ((9 / 10 : ℝ) ^ n * (81 / 100) * (d (n + 2) + 2) + (9 / 10) ^ n * (d n + 2)) / 2 ≤
      Γ (n + 1) - (Γ n + Γ (n + 2)) / 2 := by
  rw [Γ_lap]
  have hd1 : (d (n + 2) : ℝ) ≤ 2 * (n + 2) := by exact_mod_cast d_le_two_mul (n + 2)
  have hd2 : (d n : ℝ) ≤ 2 * n := by exact_mod_cast d_le_two_mul n
  have ht : (0 : ℝ) < (9 / 10) ^ n := by positivity
  have h := lam_pow_ge n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-! ## The displacement at a return -/

/-- **The return potential.** -/
noncomputable def L (q : ℕ × ℤ) : ℝ := (9 / 10 : ℝ) ^ q.1 * U q + Γ q.1 + (9 / 10 : ℝ) ^ q.1 * H q.1 q.2

theorem L_nonneg (q : ℕ × ℤ) : 0 ≤ L q := by
  unfold L; have := U_nonneg q; have := Γ_nonneg q.1; positivity

theorem L_zero (Z : ℤ) : L (0, Z) = U (0, Z) := by simp [L, Γ, H]

theorem L_le (q : ℕ × ℤ) : L q ≤ U q + 28800 + 2 * q.1 + 1 := by
  unfold L
  have ht : (9 / 10 : ℝ) ^ q.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht0 : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ q.1 := by positivity
  have hH : (H q.1 q.2 : ℝ) ≤ 2 * q.1 + 1 := by
    have := H_le q.1 q.2; have := d_le_two_mul q.1
    exact_mod_cast (show H q.1 q.2 ≤ 2 * q.1 + 1 by omega)
  have := U_nonneg q; have := Γ_le q.1
  have hH0 : (0 : ℝ) ≤ H q.1 q.2 := Nat.cast_nonneg _
  nlinarith

/-- **During an excursion the return potential is a supermartingale.** -/
theorem L_drift_pos (p : ℕ) (Z : ℤ) (hp : p ≠ 0) : Pv L (p, Z) ≤ L (p, Z) := by
  have hU0 := U_nonneg (p, Z)
  cases hz : zo Z
  · -- holding step
    have hc := cstep_even p Z
    have u1 := U_cstep (p, Z) false; have u2 := U_cstep (p, Z) true
    rw [hc false hz] at u1; rw [hc true hz] at u2
    simp only [Bool.false_eq_true, ite_false, ite_true] at u1 u2
    rw [Pv_even _ p Z hz]
    have hh := H_hold hp hz
    have hh' : (H p (Z / 2) : ℝ) + H p ((3 * Z + 1 - 3 ^ p) / 2) + 2 ≤ 2 * H p Z := by exact_mod_cast hh
    unfold L; simp only
    have ht : (0 : ℝ) < (9 / 10 : ℝ) ^ p := by positivity
    have hA : Am false + Am true = 2 * ρ := by unfold ρ; rw [← Am_avg]; ring
    have hρ := ρ_lt_one
    have k1 : (9 / 10 : ℝ) ^ p * (U (p, Z / 2) + U (p, (3 * Z + 1 - 3 ^ p) / 2)) ≤
        (9 / 10 : ℝ) ^ p * (2 * ρ * U (p, Z) + 2) := by
      apply mul_le_mul_of_nonneg_left _ ht.le; nlinarith
    have k2 : (9 / 10 : ℝ) ^ p * ((H p (Z / 2) : ℝ) + H p ((3 * Z + 1 - 3 ^ p) / 2)) ≤
        (9 / 10 : ℝ) ^ p * (2 * H p Z - 2) := by
      apply mul_le_mul_of_nonneg_left _ ht.le; linarith
    have k3 : (9 / 10 : ℝ) ^ p * (2 * ρ * U (p, Z)) ≤ (9 / 10 : ℝ) ^ p * (2 * U (p, Z)) := by
      apply mul_le_mul_of_nonneg_left _ ht.le; nlinarith
    nlinarith
  · -- jump
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
    have hc := cstep_odd_pos (n + 1) Z
    have u1 := U_cstep (n + 1, Z) false; have u2 := U_cstep (n + 1, Z) true
    rw [hc false hz hp] at u1; rw [hc true hz hp] at u2
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_sub_cancel] at u1 u2
    rw [Pv_odd_pos _ (n + 1) Z hz hp]
    simp only [Nat.add_sub_cancel]
    have h0 : H (n + 1) Z = 0 := H_odd hz
    have hH1 : (H (n + 1 + 1) ((3 * Z + 1) / 2) : ℝ) ≤ d (n + 2) + 1 := by exact_mod_cast H_le _ _
    have hH2 : (H n ((Z - 3 ^ n) / 2) : ℝ) ≤ d n + 1 := by exact_mod_cast H_le _ _
    have hpay := Γ_pays n
    have hθ := theta_ineq
    unfold L; simp only [h0, Nat.cast_zero, mul_zero, add_zero]
    rw [show n + 1 + 1 = n + 2 by ring] at hH1 u1 ⊢
    have ht : (0 : ℝ) < (9 / 10 : ℝ) ^ n := by positivity
    have e2 : (9 / 10 : ℝ) ^ (n + 2) = (9 / 10) ^ n * (81 / 100) := by rw [pow_add]; norm_num
    have e1 : (9 / 10 : ℝ) ^ (n + 1) = (9 / 10) ^ n * (9 / 10) := pow_succ _ _
    rw [e2, e1]
    have hAf : Am false = Real.sqrt (1 / 2) := by simp [Am]
    have hAt : Am true = Real.sqrt (3 / 2) := by simp [Am]
    rw [hAf] at u1; rw [hAt] at u2
    set a := (9 / 10 : ℝ) ^ n
    set u := U (n + 1, Z)
    set s2 := Real.sqrt (1 / 2)
    set s3 := Real.sqrt (3 / 2)
    have m1 : a * (81 / 100) * U (n + 2, (3 * Z + 1) / 2) ≤ a * (81 / 100) * (s2 * u + 1) :=
      mul_le_mul_of_nonneg_left u1 (by positivity)
    have m1' : a * U (n, (Z - 3 ^ n) / 2) ≤ a * (s3 * u + 1) := mul_le_mul_of_nonneg_left u2 ht.le
    have m2 : a * ((81 / 100) * s2 + s3) * u ≤ a * (2 * (9 / 10)) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ ht.le) hU0
    have m3 : a * (81 / 100) * (H (n + 2) ((3 * Z + 1) / 2) : ℝ) ≤ a * (81 / 100) * (d (n + 2) + 1) :=
      mul_le_mul_of_nonneg_left hH1 (by positivity)
    have m3' : a * (H n ((Z - 3 ^ n) / 2) : ℝ) ≤ a * (d n + 1) := mul_le_mul_of_nonneg_left hH2 ht.le
    have k1 : a * (81 / 100) * (s2 * u + 1) + a * (s3 * u + 1) = a * ((81 / 100) * s2 + s3) * u +
        a * (81 / 100) + a := by ring
    have k2 : ((9 / 10 : ℝ) ^ n * (81 / 100) * (d (n + 2) + 2) + (9 / 10) ^ n * (d n + 2)) =
        a * (81 / 100) * (d (n + 2) + 1) + a * (d n + 1) + a * (81 / 100) + a := by ring
    rw [k2] at hpay
    linarith

/-- **One step from level `0`**: the mean return potential is at most `ρ U + C₀`, `C₀ = 28803`. -/
theorem d_one : d 1 = 1 := by unfold d; exact mult_three_pow_sub_one_odd odd_one

theorem L_level0 (Z : ℤ) : Pv L (0, Z) ≤ ρ * U (0, Z) + 28803 := by
  have hU0 := U_nonneg (0, Z)
  have hA : Am false + Am true = 2 * ρ := by unfold ρ; rw [← Am_avg]; ring
  cases hz : zo Z
  · have hc := cstep_even 0 Z
    have u1 := U_cstep (0, Z) false; have u2 := U_cstep (0, Z) true
    rw [hc false hz] at u1; rw [hc true hz] at u2
    simp only [Bool.false_eq_true, ite_false, ite_true] at u1 u2
    rw [Pv_even _ 0 Z hz, L_zero, L_zero]
    nlinarith
  · have u1 := U_cstep (0, Z) false; have u2 := U_cstep (0, Z) true
    rw [cstep_odd_zero Z false hz] at u1; rw [cstep_odd_zero Z true hz] at u2
    simp only [Bool.false_eq_true, ite_false, ite_true] at u1 u2
    rw [Pv_odd_zero _ Z hz]
    have l1 : L (1, (3 * Z + 1) / 2) ≤ 9 / 10 * U (1, (3 * Z + 1) / 2) + 28800 + 9 / 10 * 2 := by
      unfold L; simp only [pow_one]
      have := Γ_le 1
      have hH : (H 1 ((3 * Z + 1) / 2) : ℝ) ≤ 2 := by
        have := H_le 1 ((3 * Z + 1) / 2); have := d_one
        exact_mod_cast (show H 1 ((3 * Z + 1) / 2) ≤ 2 by omega)
      linarith
    have l2 : L (1, (1 - 3 * Z) / 2) ≤ 9 / 10 * U (1, (1 - 3 * Z) / 2) + 28800 + 9 / 10 * 2 := by
      unfold L; simp only [pow_one]
      have := Γ_le 1
      have hH : (H 1 ((1 - 3 * Z) / 2) : ℝ) ≤ 2 := by
        have := H_le 1 ((1 - 3 * Z) / 2); have := d_one
        exact_mod_cast (show H 1 ((1 - 3 * Z) / 2) ≤ 2 by omega)
      linarith
    have hAU : Am false * U (0, Z) + Am true * U (0, Z) = 2 * ρ * U (0, Z) := by rw [← add_mul, hA]
    have : 0 ≤ ρ * U (0, Z) := mul_nonneg ρ_pos.le hU0
    linarith

/-! ## Absorption -/

/-- The pair after reading the parities `xs`. -/
def crun : ℕ × ℤ → List Bool → ℕ × ℤ
  | q, [] => q
  | q, x :: xs => crun (cstep q x) xs

theorem crun_append (q : ℕ × ℤ) (xs ys : List Bool) : crun q (xs ++ ys) = crun (crun q xs) ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- Some bit string of length `j` leads to absorption. -/
def Reach (q : ℕ × ℤ) (j : ℕ) : Prop := ∃ xs : List Bool, xs.length = j ∧ crun q xs = (0, 0)

open Classical in
/-- `xi q = 4^(−ℓ(q))`, `ℓ(q)` the length of a shortest absorbing bit string (`0` if there is none). -/
noncomputable def xi (q : ℕ × ℤ) : ℝ := if h : ∃ j, Reach q j then (1 / 4 : ℝ) ^ Nat.find h else 0

theorem xi_nonneg (q : ℕ × ℤ) : 0 ≤ xi q := by unfold xi; split_ifs <;> positivity

theorem xi_le_one (q : ℕ × ℤ) : xi q ≤ 1 := by
  unfold xi; split_ifs
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · norm_num

theorem xi_ge {q : ℕ × ℤ} {j : ℕ} (h : Reach q j) : (1 / 4 : ℝ) ^ j ≤ xi q := by
  classical
  have he : ∃ j, Reach q j := ⟨j, h⟩
  unfold xi; simp only [he, ↓reduceDIte]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.find_min' he h)

/-- **Off the absorbing state the mean of `xi` after one step is at least twice `xi`.** -/
theorem xi_drift (q : ℕ × ℤ) (hq : q ≠ (0, 0)) : 2 * xi q ≤ Pv xi q := by
  classical
  have h0 := xi_nonneg (cstep q false); have h1 := xi_nonneg (cstep q true)
  unfold Pv
  by_cases he : ∃ j, Reach q j
  · have hx : xi q = (1 / 4 : ℝ) ^ Nat.find he := by unfold xi; simp only [he, ↓reduceDIte]
    obtain ⟨xs, hl, hxs⟩ := Nat.find_spec he
    rcases xs with _ | ⟨b, xs⟩
    · exact absurd hxs hq
    · simp only [List.length_cons] at hl
      have hr : Reach (cstep q b) xs.length := ⟨xs, rfl, hxs⟩
      have := xi_ge hr
      have e : (1 / 4 : ℝ) ^ Nat.find he = (1 / 4) ^ xs.length * (1 / 4) := by rw [← hl, pow_succ]
      rw [hx, e]
      cases b <;> nlinarith [pow_nonneg (show (0:ℝ) ≤ 1/4 by norm_num) xs.length]
  · have : xi q = 0 := by unfold xi; simp only [he, ↓reduceDIte]
    rw [this]; linarith

theorem zo_of_mod {W : ℤ} (h : W % 2 = 1) : zo W = true := by unfold zo; simp; omega
theorem zo_of_mod' {W : ℤ} (h : W % 2 = 0) : zo W = false := by unfold zo; simp; omega

/-- **One explicit stretch toward absorption**: from level `0` and `Z ≠ 0`, at most three steps reach level `0`
again with a smaller `|Z|`. -/
theorem natAbs_lt_iff' (a b : ℤ) : a.natAbs < b.natAbs ↔ max a (-a) < max b (-b) := by
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_eq_max_neg, abs_eq_max_neg]

theorem shrink (Z : ℤ) (hZ : Z ≠ 0) : ∃ xs : List Bool, xs.length ≤ 3 ∧ ∃ Z', crun (0, Z) xs = (0, Z') ∧
    Z'.natAbs < Z.natAbs := by
  by_cases he : Z % 2 = 0
  · refine ⟨[false], by simp, Z / 2, ?_, by rw [natAbs_lt_iff']; omega⟩
    simp [crun, cstep_even 0 Z false (zo_of_mod' he)]
  have ho : Z % 2 = 1 := by omega
  by_cases h1 : Z = 1
  · subst h1
    refine ⟨[false, false, true], by simp, 0, ?_, by simp⟩
    have a1 : cstep (0, 1) false = (1, 2) := by rw [cstep_odd_zero 1 false (by decide)]; norm_num
    have a2 : cstep (1, 2) false = (1, 1) := by rw [cstep_even 1 2 false (by decide)]; norm_num
    have a3 : cstep (1, 1) true = (0, 0) := by rw [cstep_odd_pos 1 1 true (by decide) one_ne_zero]; norm_num
    simp [crun, a1, a2, a3]
  by_cases h1' : Z = -1
  · subst h1'
    refine ⟨[true, false, true], by simp, 0, ?_, by simp⟩
    have a1 : cstep (0, -1) true = (1, 2) := by rw [cstep_odd_zero (-1) true (by decide)]; norm_num
    have a2 : cstep (1, 2) false = (1, 1) := by rw [cstep_even 1 2 false (by decide)]; norm_num
    have a3 : cstep (1, 1) true = (0, 0) := by rw [cstep_odd_pos 1 1 true (by decide) one_ne_zero]; norm_num
    simp [crun, a1, a2, a3]
  by_cases h3 : Z % 4 = 3
  · have hz1 : zo ((3 * Z + 1) / 2) = true := zo_of_mod (by omega)
    refine ⟨[false, true], by simp, ((3 * Z + 1) / 2 - 1) / 2, ?_, ?_⟩
    · simp only [crun, cstep_odd_zero Z false (zo_of_mod ho), Bool.false_eq_true, ite_false]
      rw [cstep_odd_pos 1 _ true hz1 one_ne_zero]; simp
    · rw [natAbs_lt_iff']; omega
  · have hz1 : zo ((1 - 3 * Z) / 2) = true := zo_of_mod (by omega)
    refine ⟨[true, true], by simp, ((1 - 3 * Z) / 2 - 1) / 2, ?_, ?_⟩
    · simp only [crun, cstep_odd_zero Z true (zo_of_mod ho), ite_true]
      rw [cstep_odd_pos 1 _ true hz1 one_ne_zero]; simp
    · rw [natAbs_lt_iff']; omega

theorem reach_level0 : ∀ (N : ℕ) (Z : ℤ), Z.natAbs ≤ N → ∃ j ≤ 3 * N, Reach (0, Z) j := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Z hZ
    by_cases h0 : Z = 0
    · exact ⟨0, by omega, [], rfl, by simp [crun, h0]⟩
    · obtain ⟨xs, hl, Z', hc, hlt⟩ := shrink Z h0
      obtain ⟨j, hj, ys, hys, hr⟩ := ih Z'.natAbs (by omega) Z' le_rfl
      refine ⟨xs.length + j, by omega, xs ++ ys, by simp [hys], ?_⟩
      rw [crun_append, hc, hr]

/-- **Uniform absorption from a bounded set at level `0`.** -/
theorem xi_small (N : ℕ) (Z : ℤ) (hZ : Z.natAbs ≤ N) : (1 / 64 : ℝ) ^ N ≤ xi (0, Z) := by
  obtain ⟨j, hj, hr⟩ := reach_level0 N Z hZ
  calc (1 / 64 : ℝ) ^ N = (1 / 4) ^ (3 * N) := by rw [pow_mul]; norm_num
    _ ≤ (1 / 4) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    _ ≤ xi (0, Z) := xi_ge hr

end Collatz.Chain
