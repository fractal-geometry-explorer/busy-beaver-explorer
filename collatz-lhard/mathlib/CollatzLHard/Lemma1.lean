import CollatzLHard.Fourier
import CollatzLHard.Valuation

/-!
# Lemma 1: exceptional differences and the L² bound (6)

* `three_pow_sub_one_not_dvd`: for `0 < e < 2^(t−1)`, `2^(t+1) ∤ 3^e − 1`, so the orbit of an odd frequency under
  multiplication by 3 modulo `2^(t+1)` has `P = 2^(t−1)` distinct elements (`orbit_injective`).
* `card_exceptional_le`: **the size of the exceptional set E.**  If multiplication by `g` has distinct orbits of length
  `P` on the relevant frequencies and the Fourier masses sum to at most one, the number of `d < P` with mass more than
  `θ` on `g^d B` is at most `|B|/θ`.  (The draft: `|E|/P ≤ (|B|/P)/w^(−6)`.)
* `l1_ge_of_l2`: `E|g| ≥ ‖g‖₂² / ‖g‖∞`, the last step of (6).
* `projection_lower`: the triangle-inequality step of (6): if `f_i` has Fourier mass at least `a²` on `S` and every
  other `f_j` has mass at most `b²` there, then `Σ_j λ_j f_j` has mass at least `(a|λ_i| − b Σ_{j≠i} |λ_j|)²` there.
-/

namespace Collatz

/-- `2^(t+1) ∤ 3^e − 1` for `0 < e < 2^(t−1)`, `t ≥ 1`. -/
theorem three_pow_sub_one_not_dvd {t e : ℕ} (he0 : 0 < e) (he : e < 2 ^ (t - 1)) :
    ¬ 2 ^ (t + 1) ∣ 3 ^ e - 1 := by
  intro hd
  have hpos : 3 ^ e - 1 ≠ 0 := by
    have : 3 ≤ 3 ^ e := Nat.le_self_pow he0.ne' 3
    omega
  have hm : t + 1 ≤ multiplicity 2 (3 ^ e - 1) :=
    (Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, Nat.pos_of_ne_zero hpos⟩ : FiniteMultiplicity 2 (3 ^ e - 1)).pow_dvd_iff_le_multiplicity.mp hd
  rcases Nat.even_or_odd e with hev | hod
  · rw [mult_three_pow_sub_one_even he0.ne' hev] at hm
    have : multiplicity 2 e ≤ t - 2 := by
      have hfin : FiniteMultiplicity 2 e := Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, he0⟩
      by_contra hc; push Not at hc
      have : 2 ^ (t - 1) ∣ e := hfin.pow_dvd_iff_le_multiplicity.mpr (by omega)
      exact absurd (Nat.le_of_dvd he0 this) (by omega)
    have ht : 2 ≤ t := by
      by_contra hc; push Not at hc
      interval_cases t <;> simp at he <;> omega
    omega
  · rw [mult_three_pow_sub_one_odd hod] at hm
    have ht : 1 ≤ t := by
      by_contra hc; push Not at hc; interval_cases t; simp at he; omega
    omega

/-- **Size of the exceptional set** (abstract form).  `μ ≥ 0` with total at most `1`; for each `b ∈ B` the map
`d ↦ g^d b` is injective on `range P`.  Then fewer than `|B|/θ` of the `d < P` carry mass above `θ` on `g^d B`. -/
theorem card_exceptional_le {α : Type*} [Fintype α] [DecidableEq α] [Monoid α] (μ : α → ℝ) (hμ : ∀ h, 0 ≤ μ h)
    (hμ1 : ∑ h, μ h ≤ 1) (g : α) (B : Finset α) (P : ℕ)
    (hinj : ∀ b ∈ B, Set.InjOn (fun d : ℕ => g ^ d * b) (Finset.range P)) (θ : ℝ) :
    ((Finset.range P).filter (fun d => θ < ∑ b ∈ B, μ (g ^ d * b))).card * θ ≤ B.card := by
  have htot : ∑ d ∈ Finset.range P, ∑ b ∈ B, μ (g ^ d * b) ≤ B.card := by
    rw [Finset.sum_comm]
    calc ∑ b ∈ B, ∑ d ∈ Finset.range P, μ (g ^ d * b)
        ≤ ∑ b ∈ B, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro b hb
          rw [← Finset.sum_image (f := μ) (g := fun d : ℕ => g ^ d * b) (hinj b hb)]
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun h _ _ => hμ h)) hμ1
      _ = B.card := by simp
  calc ((Finset.range P).filter (fun d => θ < ∑ b ∈ B, μ (g ^ d * b))).card * θ
      = ∑ d ∈ (Finset.range P).filter (fun d => θ < ∑ b ∈ B, μ (g ^ d * b)), θ := by simp
    _ ≤ ∑ d ∈ (Finset.range P).filter (fun d => θ < ∑ b ∈ B, μ (g ^ d * b)), ∑ b ∈ B, μ (g ^ d * b) :=
        Finset.sum_le_sum fun d hd => (Finset.mem_filter.mp hd).2.le
    _ ≤ ∑ d ∈ Finset.range P, ∑ b ∈ B, μ (g ^ d * b) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun d _ _ => Finset.sum_nonneg fun b _ => hμ _)
    _ ≤ B.card := htot

/-- The orbit of an odd residue under multiplication by 3 modulo `2^(t+1)` has `2^(t−1)` distinct elements. -/
theorem orbit_injective (t : ℕ) (b : ZMod (2 ^ (t + 1))) (hb : IsUnit b) :
    Set.InjOn (fun d : ℕ => (3 : ZMod (2 ^ (t + 1))) ^ d * b) (Finset.range (2 ^ (t - 1))) := by
  have hu : IsUnit (3 : ZMod (2 ^ (t + 1))) := by
    rw [show (3 : ZMod (2 ^ (t + 1))) = ((3 : ℕ) : ZMod (2 ^ (t + 1))) by norm_cast,
      ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right _ (by norm_num)
  have key : ∀ a c : ℕ, a < c → c < 2 ^ (t - 1) → (3 : ZMod (2 ^ (t + 1))) ^ a = 3 ^ c → False := by
    intro a c hac hc h3
    have h1 : (3 : ZMod (2 ^ (t + 1))) ^ (c - a) = 1 := by
      have : (3 : ZMod (2 ^ (t + 1))) ^ a * 3 ^ (c - a) = 3 ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hac.le, mul_one, h3]
      exact (hu.pow a).mul_left_cancel this
    apply three_pow_sub_one_not_dvd (t := t) (e := c - a) (by omega) (by omega)
    have h2 : ((3 ^ (c - a) : ℕ) : ZMod (2 ^ (t + 1))) = ((1 : ℕ) : ZMod (2 ^ (t + 1))) := by
      push_cast; exact h1
    rw [ZMod.natCast_eq_natCast_iff] at h2
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp h2.symm
  intro d1 hd1 d2 hd2 heq
  simp only [Finset.coe_range, Set.mem_Iio] at hd1 hd2
  have h3 : (3 : ZMod (2 ^ (t + 1))) ^ d1 = 3 ^ d2 := hb.mul_left_injective heq
  rcases lt_trichotomy d1 d2 with h | h | h
  · exact (key d1 d2 h hd2 h3).elim
  · exact h
  · exact (key d2 d1 h hd1 h3.symm).elim

/-! ## The L² bound (6) -/

variable {N : ℕ} [NeZero N]

/-- Fourier mass of `f` on a set of frequencies. -/
noncomputable def mass (f : ZMod N → ℂ) (S : Finset (ZMod N)) : ℝ := ∑ h ∈ S, ‖fhat f h‖ ^ 2

theorem fhat_lin {m : ℕ} (f : Fin m → ZMod N → ℂ) (l : Fin m → ℝ) (h : ZMod N) :
    fhat (fun x => ∑ j, (l j : ℂ) * f j x) h = ∑ j, (l j : ℂ) * fhat (f j) h := by
  simp only [fhat, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The Fourier coefficients on `S` as a vector of `EuclideanSpace ℂ S`. -/
noncomputable def coeffVec (f : ZMod N → ℂ) (S : Finset (ZMod N)) : EuclideanSpace ℂ S :=
  (WithLp.equiv 2 _).symm (fun h => fhat f h)

theorem norm_coeffVec (f : ZMod N → ℂ) (S : Finset (ZMod N)) : ‖coeffVec f S‖ = Real.sqrt (mass f S) := by
  rw [EuclideanSpace.norm_eq, mass]
  congr 1
  simp only [coeffVec]
  rw [← Finset.sum_coe_sort S]
  rfl

/-- **The projection step of (6).**  If `√(mass f_i S) ≥ a` and `√(mass f_j S) ≤ b` for `j ≠ i`, the combination
`Σ λ_j f_j` has `√mass ≥ a |λ_i| − b Σ_{j≠i} |λ_j|` on `S`. -/
theorem projection_lower {m : ℕ} (f : Fin m → ZMod N → ℂ) (l : Fin m → ℝ) (S : Finset (ZMod N)) (i : Fin m)
    {a b : ℝ} (ha : a ≤ Real.sqrt (mass (f i) S)) (hb : ∀ j ≠ i, Real.sqrt (mass (f j) S) ≤ b) :
    a * |l i| - b * ∑ j ∈ Finset.univ.erase i, |l j| ≤
      Real.sqrt (mass (fun x => ∑ j, (l j : ℂ) * f j x) S) := by
  rw [← norm_coeffVec]
  have hv : coeffVec (fun x => ∑ j, (l j : ℂ) * f j x) S = ∑ j, (l j : ℂ) • coeffVec (f j) S := by
    ext h
    simp [coeffVec, fhat_lin]
  rw [hv, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : ‖(l i : ℂ) • coeffVec (f i) S‖ ≥ a * |l i| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_coeffVec, mul_comm]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have h2 : ‖∑ j ∈ Finset.univ.erase i, (l j : ℂ) • coeffVec (f j) S‖ ≤ b * ∑ j ∈ Finset.univ.erase i, |l j| := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_coeffVec, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb j (Finset.ne_of_mem_erase hj)) (abs_nonneg _)
  have := norm_sub_le ((l i : ℂ) • coeffVec (f i) S + ∑ j ∈ Finset.univ.erase i, (l j : ℂ) • coeffVec (f j) S)
    (∑ j ∈ Finset.univ.erase i, (l j : ℂ) • coeffVec (f j) S)
  rw [add_sub_cancel_right] at this
  linarith

/-- The last step of (6): `Σ|g| ≥ Σ|g|² / K` when `|g| ≤ K`. -/
theorem l1_ge_of_l2 {α : Type*} [Fintype α] (g : α → ℝ) {K : ℝ} (hK : 0 < K) (hg : ∀ x, |g x| ≤ K) :
    (∑ x, g x ^ 2) / K ≤ ∑ x, |g x| := by
  rw [div_le_iff₀ hK, Finset.sum_mul]
  apply Finset.sum_le_sum; intro x _
  rw [← sq_abs]; nlinarith [abs_nonneg (g x), hg x]

end Collatz
