import Mathlib

/-!
# Fourier analysis on `ZMod N` for Lemma 1

Coefficients `fhat f h = N⁻¹ Σ_x f x ψ(−hx)` with `ψ = ZMod.stdAddChar` (so `ψ(j) = exp(2πij/N)`).

* `parseval`: `Σ_h |fhat f h|² = N⁻¹ Σ_x |f x|²`.
* `fhat_shift`: shifting `f` by `c` multiplies `fhat f h` by `ψ(hc)`.
* `shift_energy`: `N⁻¹ Σ_x |f(x + c) − f x|² = Σ_h |ψ(hc) − 1|² |fhat f h|²`.
* `mass_outside_le`: **the Fourier concentration step of Lemma 1**.  If the average over a set `C` of shifts of
  `N⁻¹ Σ_x |f(x + c) − f x|²` is at most `ε`, and every frequency `h` outside `B` has
  `Re (|C|⁻¹ Σ_{c ∈ C} ψ(hc)) ≤ 1/2`, then the Fourier mass outside `B` is at most `ε`.
-/

namespace Collatz

open ComplexConjugate

variable {N : ℕ} [NeZero N]

local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod N) ℂ)

/-- Normalized Fourier coefficient. -/
noncomputable def fhat (f : ZMod N → ℂ) (h : ZMod N) : ℂ := (N : ℂ)⁻¹ * ∑ x, f x * ψ (-(h * x))

theorem psi_conj (a : ZMod N) : conj (ψ a) = ψ (-a) := (AddChar.map_neg_eq_conj ψ a).symm

theorem sum_psi (b : ZMod N) : ∑ h : ZMod N, ψ (h * b) = if b = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

theorem normSq_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Parseval.** -/
theorem parseval (f : ZMod N → ℂ) : ∑ h, ‖fhat f h‖ ^ 2 = (N : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, normSq_eq]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  -- expand both coefficients
  have : ∀ h, fhat f h * conj (fhat f h) =
      (N : ℂ)⁻¹ * (N : ℂ)⁻¹ * ∑ x, ∑ y, f x * conj (f y) * ψ (h * (y - x)) := by
    intro h
    simp only [fhat, map_mul, map_inv₀, map_natCast, map_sum, psi_conj]
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [show h * (y - x) = -(h * x) + - -(h * y) by ring, AddChar.map_add_eq_mul]
    ring
  simp only [this]
  set c : ℂ := (N : ℂ)⁻¹ * (N : ℂ)⁻¹
  calc ∑ h, c * ∑ x, ∑ y, f x * conj (f y) * ψ (h * (y - x))
      = c * ∑ x, ∑ y, f x * conj (f y) * ∑ h, ψ (h * (y - x)) := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ = c * ∑ x, f x * conj (f x) * N := by
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        simp only [sum_psi, sub_eq_zero, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq']; simp
    _ = (N : ℂ)⁻¹ * ∑ x, f x * conj (f x) := by
        rw [← Finset.sum_mul]; simp only [c]; field_simp

theorem fhat_sub (f g : ZMod N → ℂ) (h : ZMod N) : fhat (f - g) h = fhat f h - fhat g h := by
  simp only [fhat, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem fhat_shift (f : ZMod N → ℂ) (c h : ZMod N) : fhat (fun x => f (x + c)) h = ψ (h * c) * fhat f h := by
  simp only [fhat]
  have : ∑ x, f (x + c) * ψ (-(h * x)) = ∑ x, f (x + c) * ψ (-(h * (x + c))) * ψ (h * c) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
  rw [this, ← Finset.sum_mul, Fintype.sum_equiv (Equiv.addRight c)
    (fun x => f (x + c) * ψ (-(h * (x + c)))) (fun y => f y * ψ (-(h * y))) (fun x => rfl)]
  ring

theorem norm_psi (a : ZMod N) : ‖ψ a‖ = 1 := AddChar.norm_apply ψ a

theorem norm_sub_one_sq {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z; rw [hz, Complex.normSq_apply] at this; nlinarith
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith

/-- `N⁻¹ Σ_x |f(x + c) − f x|² = Σ_h |ψ(hc) − 1|² |fhat f h|²`. -/
theorem shift_energy (f : ZMod N → ℂ) (c : ZMod N) :
    (N : ℝ)⁻¹ * ∑ x, ‖f (x + c) - f x‖ ^ 2 = ∑ h, (2 - 2 * (ψ (h * c)).re) * ‖fhat f h‖ ^ 2 := by
  have := parseval (fun x => f (x + c) - f x)
  rw [← this]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : (fun x => f (x + c) - f x) = (fun x => f (x + c)) - f := rfl
  rw [e, fhat_sub, fhat_shift, ← sub_one_mul, norm_mul, mul_pow, norm_sub_one_sq (norm_psi _)]

/-- **Fourier concentration (Lemma 1).** -/
theorem mass_outside_le {ι : Type*} (f : ZMod N → ℂ) (C : Finset ι) (sh : ι → ZMod N) (hC : C.Nonempty)
    (B : Finset (ZMod N)) (ε : ℝ)
    (hε : (C.card : ℝ)⁻¹ * ∑ c ∈ C, (N : ℝ)⁻¹ * ∑ x, ‖f (x + sh c) - f x‖ ^ 2 ≤ ε)
    (hB : ∀ h ∉ B, ((C.card : ℂ)⁻¹ * ∑ c ∈ C, ψ (h * sh c)).re ≤ 1 / 2) :
    ∑ h ∈ Finset.univ \ B, ‖fhat f h‖ ^ 2 ≤ ε := by
  have hcard : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  set w : ZMod N → ℝ := fun h => (C.card : ℝ)⁻¹ * ∑ c ∈ C, (2 - 2 * (ψ (h * sh c)).re) with hw
  have hre : ∀ h, w h = 2 - 2 * ((C.card : ℂ)⁻¹ * ∑ c ∈ C, ψ (h * sh c)).re := by
    intro h
    simp only [hw, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [show ((C.card : ℂ)⁻¹ * ∑ c ∈ C, ψ (h * sh c)).re = (C.card : ℝ)⁻¹ * ∑ c ∈ C, (ψ (h * sh c)).re by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]]
    field_simp
  have hw0 : ∀ h, 0 ≤ w h := by
    intro h; simp only [hw]
    apply mul_nonneg (inv_nonneg.mpr hcard.le)
    apply Finset.sum_nonneg; intro c _
    have := Complex.re_le_norm (ψ (h * sh c)); rw [norm_psi] at this; linarith
  have hw1 : ∀ h ∉ B, 1 ≤ w h := by intro h hh; rw [hre]; linarith [hB h hh]
  have htot : ∑ h, w h * ‖fhat f h‖ ^ 2 ≤ ε := by
    refine le_trans (le_of_eq ?_) hε
    simp_rw [shift_energy]
    simp only [hw, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  calc ∑ h ∈ Finset.univ \ B, ‖fhat f h‖ ^ 2
      ≤ ∑ h ∈ Finset.univ \ B, w h * ‖fhat f h‖ ^ 2 := by
        apply Finset.sum_le_sum; intro h hh
        have := hw1 h (Finset.mem_sdiff.mp hh).2
        nlinarith [sq_nonneg ‖fhat f h‖]
    _ ≤ ∑ h, w h * ‖fhat f h‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun h _ _ => mul_nonneg (hw0 h) (sq_nonneg _))
    _ ≤ ε := htot

/-- `|ψ(j) − 1| ≥ 4|j|/N` for the least absolute representative `j`. -/
theorem norm_psi_sub_one_ge (h : ZMod N) :
    4 * |(h.valMinAbs : ℝ)| / N ≤ ‖ψ h - 1‖ := by
  set j := h.valMinAbs
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hz : ψ h = Complex.exp (Complex.I * ((2 * Real.pi * j / N : ℝ) : ℂ)) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs h]
    rw [ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  rw [hz, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  have hj2 : 2 * |(j : ℝ)| ≤ N := by
    have := ZMod.natAbs_valMinAbs_le h
    have h2 : 2 * j.natAbs ≤ N := by omega
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h2
  have hx : 2 * Real.pi * j / N / 2 = Real.pi * j / N := by ring
  rw [hx]
  have key : 2 / Real.pi * (Real.pi * |(j : ℝ)| / N) ≤ |Real.sin (Real.pi * j / N)| := by
    have h0 : 0 ≤ Real.pi * |(j : ℝ)| / N := by positivity
    have h1 : Real.pi * |(j : ℝ)| / N ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hN (by norm_num)]; nlinarith [Real.pi_pos]
    have := Real.mul_le_sin h0 h1
    rcases abs_cases (j : ℝ) with ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [ha] at this ⊢; exact this.trans (le_abs_self _)
    · rw [ha] at this ⊢
      rw [show Real.pi * (j : ℝ) / N = -(Real.pi * -(j : ℝ) / N) by ring, Real.sin_neg, abs_neg]
      exact this.trans (le_abs_self _)
  have : 2 / Real.pi * (Real.pi * |(j : ℝ)| / N) = 2 * |(j : ℝ)| / N := by
    field_simp
  have e4 : 4 * |(j : ℝ)| / N = 2 * (2 * |(j : ℝ)| / N) := by ring
  rw [e4]; linarith

/-- **The geometric sum bound**: `|Σ_{c<Q} ψ(hc)| ≤ N/(2|j|)`, `j` the least absolute representative of `h ≠ 0`. -/
theorem geom_bound (h : ZMod N) (hj : h.valMinAbs ≠ 0) (Q : ℕ) :
    ‖∑ c ∈ Finset.range Q, ψ (h * c)‖ ≤ N / (2 * |(h.valMinAbs : ℝ)|) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hjpos : 0 < |(h.valMinAbs : ℝ)| := by rw [abs_pos]; exact_mod_cast hj
  have hlow := norm_psi_sub_one_ge h
  have hpos : 0 < ‖ψ h - 1‖ := lt_of_lt_of_le (by positivity) hlow
  have hne : ψ h ≠ 1 := by intro e; rw [e, sub_self, norm_zero] at hpos; exact lt_irrefl _ hpos
  have hpow : ∀ c : ℕ, ψ (h * c) = ψ h ^ c := by
    intro c; rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  simp only [hpow]
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖ψ h ^ Q - 1‖ ≤ 2 := by
    calc ‖ψ h ^ Q - 1‖ ≤ ‖ψ h ^ Q‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_psi, one_pow, norm_one]; norm_num
  calc ‖ψ h ^ Q - 1‖ / ‖ψ h - 1‖ ≤ 2 / ‖ψ h - 1‖ := div_le_div_of_nonneg_right hnum hpos.le
    _ ≤ 2 / (4 * |(h.valMinAbs : ℝ)| / N) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hlow
    _ = N / (2 * |(h.valMinAbs : ℝ)|) := by field_simp; ring

/-- **Concentration on low frequencies.**  If every shift `c < Q` has `N⁻¹ Σ_x |f(x + c) − f x|² ≤ ε` and
`N ≤ Q M`, the Fourier mass at frequencies with least absolute representative above `M` is at most `ε`. -/
theorem mass_high_le (f : ZMod N → ℂ) (Q M : ℕ) (hQ : 0 < Q) (hQM : N ≤ Q * M) (ε : ℝ)
    (hε : ∀ c < Q, (N : ℝ)⁻¹ * ∑ x, ‖f (x + c) - f x‖ ^ 2 ≤ ε) :
    ∑ h ∈ Finset.univ.filter (fun h : ZMod N => M < h.valMinAbs.natAbs), ‖fhat f h‖ ^ 2 ≤ ε := by
  set B := Finset.univ.filter (fun h : ZMod N => h.valMinAbs.natAbs ≤ M)
  have hsplit : Finset.univ.filter (fun h : ZMod N => M < h.valMinAbs.natAbs) = Finset.univ \ B := by
    ext h; simp [B]
  rw [hsplit]
  have hcard : ((Finset.range Q).card : ℝ) = Q := by simp
  apply mass_outside_le f (Finset.range Q) (fun c => (c : ZMod N)) (by simp; omega) B ε
  · rw [hcard]
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    calc (Q : ℝ)⁻¹ * ∑ c ∈ Finset.range Q, (N : ℝ)⁻¹ * ∑ x, ‖f (x + c) - f x‖ ^ 2
        ≤ (Q : ℝ)⁻¹ * ∑ c ∈ Finset.range Q, ε := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun c hc => hε c (Finset.mem_range.mp hc)
      _ = ε := by simp; field_simp
  · intro h hh
    have hj : M < h.valMinAbs.natAbs := by simpa [B] using hh
    have hj0 : h.valMinAbs ≠ 0 := by intro e; rw [e] at hj; simp at hj
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hjabs : (M : ℝ) < |(h.valMinAbs : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hj
    have hg := geom_bound h hj0 Q
    have hcardC : ((Finset.range Q).card : ℂ) = Q := by simp
    rw [hcardC]
    calc ((Q : ℂ)⁻¹ * ∑ c ∈ Finset.range Q, ψ (h * c)).re
        ≤ ‖(Q : ℂ)⁻¹ * ∑ c ∈ Finset.range Q, ψ (h * c)‖ := Complex.re_le_norm _
      _ = (Q : ℝ)⁻¹ * ‖∑ c ∈ Finset.range Q, ψ (h * c)‖ := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ (Q : ℝ)⁻¹ * (N / (2 * |(h.valMinAbs : ℝ)|)) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ 1 / 2 := by
          have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
          have hQM' : (N : ℝ) ≤ Q * M := by exact_mod_cast hQM
          rw [inv_mul_le_iff₀ hQr, div_le_iff₀ (by positivity)]
          nlinarith

/-- An antiperiodic function has no Fourier mass at frequencies `h` with `ψ(h a) = 1`. -/
theorem fhat_eq_zero_of_antiperiodic (f : ZMod N → ℂ) (a : ZMod N) (hf : ∀ x, f (x + a) = -f x)
    (h : ZMod N) (hh : ψ (h * a) = 1) : fhat f h = 0 := by
  have h1 := fhat_shift f a h
  rw [hh, one_mul] at h1
  have h2 : fhat (fun x => f (x + a)) h = -fhat f h := by
    simp only [hf, fhat, neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [h2] at h1
  have : (2 : ℂ) * fhat f h = 0 := by linear_combination -h1
  simpa using this

theorem psi_even_half {M' : ℕ} (hN : N = 2 * M') (h : ZMod N) (he : Even h.valMinAbs) :
    ψ (h * (M' : ZMod N)) = 1 := by
  obtain ⟨k, hk⟩ := he
  have : h * (M' : ZMod N) = 0 := by
    conv_lhs => rw [← ZMod.coe_valMinAbs h]
    rw [hk, show ((k + k : ℤ) : ZMod N) * (M' : ZMod N) = ((k * ((2 * M' : ℕ) : ℤ) : ℤ) : ZMod N) by
      push_cast; ring, ← hN]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_mul_left _ _
  rw [this, AddChar.map_zero_eq_one]

/-- **Lemma 1's Fourier claim**, assembled: for an antiperiodic `±1`-valued `f` on `ZMod (2M')` whose shifts by
`c < Q` change it on average by at most `ε` in square mean, the Fourier mass on **odd** frequencies of least absolute
value at most `M` is at least `1 − ε`, when `N ≤ Q M`. -/
theorem lemma1_concentration {M' : ℕ} (hN : N = 2 * M') (f : ZMod N → ℂ) (hf1 : ∀ x, ‖f x‖ = 1)
    (hanti : ∀ x, f (x + M') = -f x) (Q M : ℕ) (hQ : 0 < Q) (hQM : N ≤ Q * M) (ε : ℝ)
    (hε : ∀ c < Q, (N : ℝ)⁻¹ * ∑ x, ‖f (x + c) - f x‖ ^ 2 ≤ ε) :
    1 - ε ≤ ∑ h ∈ Finset.univ.filter
      (fun h : ZMod N => h.valMinAbs.natAbs ≤ M ∧ Odd h.valMinAbs), ‖fhat f h‖ ^ 2 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hpars : ∑ h, ‖fhat f h‖ ^ 2 = 1 := by
    rw [parseval]; simp [hf1, ZMod.card]
  have hhigh := mass_high_le f Q M hQ hQM ε hε
  have heven : ∀ h : ZMod N, Even h.valMinAbs → ‖fhat f h‖ ^ 2 = 0 := by
    intro h he; rw [fhat_eq_zero_of_antiperiodic f M' hanti h (psi_even_half hN h he)]; simp
  -- split the total mass
  have hsplit : ∑ h, ‖fhat f h‖ ^ 2 =
      ∑ h ∈ Finset.univ.filter (fun h : ZMod N => h.valMinAbs.natAbs ≤ M ∧ Odd h.valMinAbs), ‖fhat f h‖ ^ 2 +
      ∑ h ∈ Finset.univ.filter (fun h : ZMod N => ¬ (h.valMinAbs.natAbs ≤ M ∧ Odd h.valMinAbs)), ‖fhat f h‖ ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hrest : ∑ h ∈ Finset.univ.filter (fun h : ZMod N => ¬ (h.valMinAbs.natAbs ≤ M ∧ Odd h.valMinAbs)),
      ‖fhat f h‖ ^ 2 ≤ ∑ h ∈ Finset.univ.filter (fun h : ZMod N => M < h.valMinAbs.natAbs), ‖fhat f h‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun h : ZMod N => ¬ (h.valMinAbs.natAbs ≤ M ∧ Odd h.valMinAbs)))
      (fun h : ZMod N => M < h.valMinAbs.natAbs)]
    have hz : ∑ h ∈ (Finset.univ.filter (fun h : ZMod N => ¬ (h.valMinAbs.natAbs ≤ M ∧ Odd h.valMinAbs))).filter
        (fun h : ZMod N => ¬ M < h.valMinAbs.natAbs), ‖fhat f h‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hh
      exact heven h (Int.not_odd_iff_even.mp (hh.1 hh.2))
    rw [hz, add_zero]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro h; simp
    · intro h _ _; positivity
  linarith

end Collatz
