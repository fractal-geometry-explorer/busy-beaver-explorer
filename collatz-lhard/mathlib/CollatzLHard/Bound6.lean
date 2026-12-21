import CollatzLHard.Lemma1
import CollatzLHard.Parity
import CollatzLHard.Conditional

/-!
# Lemma 1: the bound (6) at good exponents

For records `f_i(v) = f(β_i + α_i v)` with unit slopes `α_i`, the Fourier coefficients of `f_i` are those of `f`
dilated by `α_i` (up to phases): `‖f̂_i(k)‖ = ‖f̂(k α_i⁻¹)‖` (`norm_fhat_affine`).  So `f_i` has on `α_i B` the mass of
`f` on `B`, and `f_j` has there the mass of `f` on `α_i α_j⁻¹ B`.  When the first is at least `a²` and the others at
most `b²`, the projection step and `E|g| ≥ ‖g‖₂²/‖g‖∞` give, for every unit `λ` (`bound6`),

  `N⁻¹ Σ_v |Σ_j λ_j f_j(v)| ≥ (a/√m − b√m)² / √m`.

The draft takes `a² = 0.99`, `b² = w^(−6)`, `m ≤ w`, giving `1/(4 w^(3/2))`.  `bound6_gfun` restates this for the
real ±1 parities `gfun` of `Conditional.lean`, where `f = pf t` and `α_j = 3^(A_j)`.
-/

namespace Collatz

open Finset

variable {N : ℕ} [NeZero N]

local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod N) ℂ)

/-- **Fourier coefficients of an affine substitution.** -/
theorem norm_fhat_affine (f : ZMod N → ℂ) (u : (ZMod N)ˣ) (β k : ZMod N) :
    ‖fhat (fun x => f (β + (u : ZMod N) * x)) k‖ = ‖fhat f (k * ↑u⁻¹)‖ := by
  have e : ∑ x, f (β + (u : ZMod N) * x) * ψ (-(k * x)) = ψ (k * ↑u⁻¹ * β) * ∑ y, f y * ψ (-(k * ↑u⁻¹ * y)) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv ⟨fun x => β + (u : ZMod N) * x, fun y => ↑u⁻¹ * (y - β), fun x => by simp,
      fun y => by simp [mul_sub, ← mul_assoc]⟩ _ _ fun x => ?_
    simp only [Equiv.coe_fn_mk]
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    rw [show k * ↑u⁻¹ * (β + ↑u * x) = k * β * ↑u⁻¹ + k * x * (↑u⁻¹ * ↑u) by ring]
    simp; ring
  simp only [fhat, e, norm_mul, norm_psi, one_mul]

/-- Mass of `f(β + u·)` on `u T` is the mass of `f` on `T`; on `v T` it is the mass of `f` on `v u⁻¹ T`. -/
theorem mass_affine (f : ZMod N → ℂ) (u v : (ZMod N)ˣ) (β : ZMod N) (T : Finset (ZMod N)) :
    mass (fun x => f (β + (u : ZMod N) * x)) (T.image (· * (v : ZMod N))) = ∑ h ∈ T, ‖fhat f (h * ↑(v * u⁻¹))‖ ^ 2 := by
  unfold mass
  rw [sum_image (fun x _ y _ hxy => v.isUnit.mul_left_injective hxy)]
  refine sum_congr rfl fun h _ => ?_
  rw [norm_fhat_affine, Units.val_mul, mul_assoc]

/-- A mass on a set is at most the mean square. -/
theorem mass_le_mean (f : ZMod N → ℂ) (S : Finset (ZMod N)) : mass f S ≤ (N : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  rw [← parseval]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity

/-- Cauchy–Schwarz: `Σ|λ_j| ≤ √m` for a unit vector. -/
theorem sum_abs_le_sqrt {m : ℕ} (l : Fin m → ℝ) (hl : ∑ j, l j ^ 2 = 1) : ∑ j, |l j| ≤ Real.sqrt m := by
  apply Real.le_sqrt_of_sq_le
  have := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun j => |l j|)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs, hl] at this
  linarith

/-- A unit vector has a coordinate of size at least `1/√m`. -/
theorem exists_large_coord {m : ℕ} (hm : 0 < m) (l : Fin m → ℝ) (hl : ∑ j, l j ^ 2 = 1) :
    ∃ i, 1 / Real.sqrt m ≤ |l i| := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => |l j|) ⟨⟨0, hm⟩, mem_univ _⟩
  refine ⟨i, ?_⟩
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ m * |l i| ^ 2 := by
    calc (1 : ℝ) = ∑ j, l j ^ 2 := hl.symm
      _ ≤ ∑ _j : Fin m, |l i| ^ 2 := sum_le_sum fun j _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hi j (mem_univ _)) 2
      _ = m * |l i| ^ 2 := by simp
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hmr)]
  have : (1 : ℝ) ≤ (|l i| * Real.sqrt m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hmr.le]; linarith
  have h0 : 0 ≤ |l i| * Real.sqrt m := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  by_contra hc
  push Not at hc
  nlinarith

/-- **The bound (6)**, abstract form.  `f` has modulus one; `f_j(x) = f(β_j + u_j x)`; on the set `T` the mass of `f` is
at least `a²` and, for `i ≠ j`, the mass of `f` on `u_i u_j⁻¹ T` is at most `b²`. -/
theorem bound6 {m : ℕ} (hm : 0 < m) (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ = 1) (β : Fin m → ZMod N)
    (u : Fin m → (ZMod N)ˣ) (T : Finset (ZMod N)) {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ^ 2 ≤ mass f T)
    (hb0 : 0 ≤ b) (hb : ∀ i j, i ≠ j → ∑ h ∈ T, ‖fhat f (h * ↑(u i * (u j)⁻¹))‖ ^ 2 ≤ b ^ 2)
    (l : Fin m → ℝ) (hl : ∑ j, l j ^ 2 = 1) (hab : b * Real.sqrt m ≤ a / Real.sqrt m) :
    (a / Real.sqrt m - b * Real.sqrt m) ^ 2 / Real.sqrt m ≤
      (N : ℝ)⁻¹ * ∑ x, ‖∑ j, (l j : ℂ) * f (β j + (u j : ZMod N) * x)‖ := by
  set F : Fin m → ZMod N → ℂ := fun j x => f (β j + (u j : ZMod N) * x)
  obtain ⟨i, hi⟩ := exists_large_coord hm l hl
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmr
  set S := T.image (· * ((u i : ZMod N)))
  have hai : a ≤ Real.sqrt (mass (F i) S) := by
    apply Real.le_sqrt_of_sq_le
    have := mass_affine f (u i) (u i) (β i) T
    simp only [mul_inv_cancel, Units.val_one, mul_one] at this
    simp only [F, S]; rw [this]; exact ha
  have hbj : ∀ j ≠ i, Real.sqrt (mass (F j) S) ≤ b := by
    intro j hj
    rw [Real.sqrt_le_left hb0]
    simp only [F, S]; rw [mass_affine]; exact hb i j (Ne.symm hj)
  have hproj := projection_lower F l S i hai hbj
  have hrest : ∑ j ∈ univ.erase i, |l j| ≤ Real.sqrt m :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => abs_nonneg _).trans (sum_abs_le_sqrt l hl)
  have hlow : a / Real.sqrt m - b * Real.sqrt m ≤ Real.sqrt (mass (fun x => ∑ j, (l j : ℂ) * F j x) S) := by
    have h1 : a / Real.sqrt m ≤ a * |l i| := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hi ha0
    have h2 : b * ∑ j ∈ univ.erase i, |l j| ≤ b * Real.sqrt m := mul_le_mul_of_nonneg_left hrest hb0
    linarith
  set G : ZMod N → ℂ := fun x => ∑ j, (l j : ℂ) * F j x
  have hG2 : (a / Real.sqrt m - b * Real.sqrt m) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ x, ‖G x‖ ^ 2 := by
    calc _ ≤ Real.sqrt (mass G S) ^ 2 := pow_le_pow_left₀ (by linarith) hlow 2
      _ = mass G S := Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)
      _ ≤ _ := mass_le_mean G S
  have hGinf : ∀ x, |‖G x‖| ≤ Real.sqrt m := by
    intro x
    rw [abs_norm]
    calc ‖G x‖ ≤ ∑ j, ‖(l j : ℂ) * F j x‖ := norm_sum_le _ _
      _ = ∑ j, |l j| := by simp [F, hf]
      _ ≤ _ := sum_abs_le_sqrt l hl
  have hl1 := l1_ge_of_l2 (fun x => ‖G x‖) hsq hGinf
  have hN : (0 : ℝ) < (N : ℝ)⁻¹ := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  calc (a / Real.sqrt m - b * Real.sqrt m) ^ 2 / Real.sqrt m ≤ ((N : ℝ)⁻¹ * ∑ x, ‖G x‖ ^ 2) / Real.sqrt m :=
        div_le_div_of_nonneg_right hG2 hsq.le
    _ = (N : ℝ)⁻¹ * ((∑ x, ‖G x‖ ^ 2) / Real.sqrt m) := by ring
    _ ≤ (N : ℝ)⁻¹ * ∑ x, ‖G x‖ := mul_le_mul_of_nonneg_left (by simpa using hl1) hN.le

/-! ## The records of Lemma 1: `f = pf t`, slopes `3^(A_j)` -/

theorem isUnit_of_odd (t : ℕ) (h : ZMod (2 ^ (t + 1))) (ho : Odd h.valMinAbs) : IsUnit h := by
  rw [← ZMod.natCast_zmod_val h, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  apply Nat.coprime_two_right.mpr
  have h1 : ((h.val : ℕ) : ℤ) = h.valMinAbs % ((2 ^ (t + 1) : ℕ) : ℤ) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs h]
    exact ZMod.val_intCast _
  have h2 : ((h.val : ℕ) : ℤ) % 2 = 1 := by
    rw [h1, Int.emod_emod_of_dvd _ (by push_cast; exact dvd_pow_self 2 (by omega))]
    exact Int.odd_iff.mp ho
  rw [Nat.odd_iff]; omega

/-- `3` as a unit modulo `2^(t+1)`. -/
def u3 (t : ℕ) : (ZMod (2 ^ (t + 1)))ˣ := ZMod.unitOfCoprime 3 (Nat.Coprime.pow_right _ (by norm_num))

theorem u3_val (t : ℕ) : ((u3 t : (ZMod (2 ^ (t + 1)))ˣ) : ZMod (2 ^ (t + 1))) = 3 := by
  simp [u3]

/-- `3^(2^(t−1)) ≡ 1 (mod 2^(t+1))` for `t ≥ 2`. -/
theorem u3_pow_P (t : ℕ) (ht : 2 ≤ t) : u3 t ^ (2 ^ (t - 1)) = 1 := by
  apply Units.val_injective
  rw [Units.val_pow_eq_pow_val, u3_val, Units.val_one]
  have hd : 2 ^ (t + 1) ∣ 3 ^ (2 ^ (t - 1)) - 1 := by
    have hpos : 0 < 3 ^ (2 ^ (t - 1)) - 1 := by
      have : 3 ≤ 3 ^ (2 ^ (t - 1)) := Nat.le_self_pow (by positivity) 3
      omega
    have hfin : FiniteMultiplicity 2 (3 ^ (2 ^ (t - 1)) - 1) := Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, hpos⟩
    apply hfin.pow_dvd_iff_le_multiplicity.mpr
    rw [mult_three_pow_sub_one_even (by positivity) (Nat.even_pow.mpr ⟨even_two, by omega⟩),
      Nat.multiplicity_prime_pow]
    omega
  have h2 : ((3 ^ (2 ^ (t - 1)) : ℕ) : ZMod (2 ^ (t + 1))) = ((1 : ℕ) : ZMod (2 ^ (t + 1))) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mpr hd |>.symm
  push_cast at h2; exact h2

/-- The exponent difference `A_i − A_j` reduced modulo `P = 2^(t−1)`. -/
def expo (t Ai Aj : ℕ) : ℕ := Int.toNat (((Ai : ℤ) - Aj) % ((2 ^ (t - 1) : ℕ) : ℤ))

theorem u3_div (t : ℕ) (ht : 2 ≤ t) (Ai Aj : ℕ) : u3 t ^ Ai * (u3 t ^ Aj)⁻¹ = u3 t ^ expo t Ai Aj := by
  have hP : u3 t ^ ((2 ^ (t - 1) : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact u3_pow_P t ht
  have hnn : 0 ≤ ((Ai : ℤ) - Aj) % ((2 ^ (t - 1) : ℕ) : ℤ) := Int.emod_nonneg _ (by positivity)
  rw [← zpow_natCast (u3 t) (expo t Ai Aj), expo, Int.toNat_of_nonneg hnn, ← zpow_eq_zpow_emod _ hP,
    zpow_sub, zpow_natCast, zpow_natCast]

/-- The pieces of the parity function: the mass of `pf t` on the frequencies `3^d T`. -/
noncomputable def dmass (t : ℕ) (T : Finset (ZMod (2 ^ (t + 1)))) (d : ℕ) : ℝ :=
  ∑ h ∈ T, ‖fhat (pf t) ((3 : ZMod (2 ^ (t + 1))) ^ d * h)‖ ^ 2

/-- **The exceptional set** `E = {d < P : mass of pf t on 3^d T exceeds θ}`. -/
noncomputable def Eset (t : ℕ) (T : Finset (ZMod (2 ^ (t + 1)))) (θ : ℝ) : Finset ℕ :=
  (range (2 ^ (t - 1))).filter (fun d => θ < dmass t T d)

/-- `|E| θ ≤ |T|` when `T` consists of odd frequencies. -/
theorem card_Eset_le (t : ℕ) (T : Finset (ZMod (2 ^ (t + 1)))) (hT : ∀ h ∈ T, Odd h.valMinAbs) (θ : ℝ) :
    (Eset t T θ).card * θ ≤ T.card := by
  have h1 : ∑ h, ‖fhat (pf t) h‖ ^ 2 ≤ 1 := by
    rw [parseval]; simp only [norm_pf, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ (by positivity)]
  exact card_exceptional_le (fun h => ‖fhat (pf t) h‖ ^ 2) (fun _ => by positivity) h1 3 T (2 ^ (t - 1))
    (fun b hb => orbit_injective t b (isUnit_of_odd t b (hT b hb))) θ

/-- Integer parities modulo `2^(t+1)`: `fsg` is `pf t` at the reduced record. -/
theorem fsg_eq_pf {m : ℕ} (B : Fin m → ℤ) (A : Fin m → ℕ) (t : ℕ) (i : Fin m) (v : ℕ) :
    ((fsg B A t i v : ℝ) : ℂ) = pf t ((B i : ZMod (2 ^ (t + 1))) + ((u3 t ^ A i : (ZMod (2 ^ (t + 1)))ˣ) :
      ZMod (2 ^ (t + 1))) * (v : ZMod (2 ^ (t + 1)))) := by
  have e : (B i : ZMod (2 ^ (t + 1))) + ((u3 t ^ A i : (ZMod (2 ^ (t + 1)))ˣ) : ZMod (2 ^ (t + 1))) *
      (v : ZMod (2 ^ (t + 1))) = ((B i + 3 ^ A i * (v : ℤ) : ℤ) : ZMod (2 ^ (t + 1))) := by
    rw [Units.val_pow_eq_pow_val, u3_val]; push_cast; ring
  rw [e, pf]
  have hv : ((((B i + 3 ^ A i * (v : ℤ) : ℤ) : ZMod (2 ^ (t + 1))).val : ℕ) : ℤ) =
      (B i + 3 ^ A i * (v : ℤ)) + 2 ^ (t + 1) * (-((B i + 3 ^ A i * (v : ℤ)) / 2 ^ (t + 1))) := by
    rw [ZMod.val_intCast, Int.emod_def]; push_cast; ring
  rw [hv, par_Tn_mod, fsg]
  have := par_le (Tn t (B i + 3 ^ A i * (v : ℤ)))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> simp [h]

theorem sum_range_zmod (n : ℕ) [NeZero n] (F : ZMod n → ℝ) :
    ∑ v ∈ range n, F (v : ZMod n) = ∑ x, F x := by
  refine sum_nbij' (fun v => (v : ZMod n)) (fun x => x.val) (fun _ _ => mem_univ _)
    (fun x _ => mem_range.mpr (ZMod.val_lt x)) (fun v hv => ZMod.val_cast_of_lt (mem_range.mp hv))
    (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)

/-- **The bound (6) for the records of Lemma 1.**  With `t ≥ 2`, frequencies `T` on which `pf t` has mass at least
`a²`, and exponents whose pairwise differences avoid the exceptional set `E(b²)`, every unit `λ` has
`Σ_{v < 2^(t+1)} |Σ_i λ_i f_i(v)| ≥ 2^(t+1) (a/√m − b√m)²/√m`. -/
theorem bound6_gfun {m : ℕ} (hm : 0 < m) (t : ℕ) (ht : 2 ≤ t) (T : Finset (ZMod (2 ^ (t + 1))))
    {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ^ 2 ≤ mass (pf t) T) (hb0 : 0 ≤ b)
    (B : Fin m → ℤ) (A : Fin m → ℕ) (hgood : ∀ i j, i ≠ j → expo t (A i) (A j) ∉ Eset t T (b ^ 2))
    (l : Fin m → ℝ) (hl : ∑ j, l j ^ 2 = 1) (hab : b * Real.sqrt m ≤ a / Real.sqrt m) :
    (a / Real.sqrt m - b * Real.sqrt m) ^ 2 / Real.sqrt m * 2 ^ (t + 1) ≤
      ∑ v ∈ range (2 ^ (t + 1)), |gfun B A l t v| := by
  have hb : ∀ i j, i ≠ j → ∑ h ∈ T, ‖fhat (pf t) (h * ↑(u3 t ^ A i * (u3 t ^ A j)⁻¹))‖ ^ 2 ≤ b ^ 2 := by
    intro i j hij
    have := hgood i j hij
    simp only [Eset, mem_filter, mem_range, not_and, not_lt] at this
    have hlt : expo t (A i) (A j) < 2 ^ (t - 1) := by
      have h0 : (0 : ℤ) < ((2 ^ (t - 1) : ℕ) : ℤ) := by positivity
      have := Int.emod_lt_of_pos ((A i : ℤ) - A j) h0
      have hnn := Int.emod_nonneg ((A i : ℤ) - A j) h0.ne'
      unfold expo; omega
    have h2 := this hlt
    rw [u3_div t ht, Units.val_pow_eq_pow_val, u3_val]
    simp only [dmass] at h2
    simpa only [mul_comm _ ((3 : ZMod (2 ^ (t + 1))) ^ _)] using h2
  have h6 := bound6 hm (pf t) (norm_pf t) (fun j => (B j : ZMod (2 ^ (t + 1)))) (fun j => u3 t ^ A j) T ha0 ha hb0
    hb l hl hab
  have hsum : ∑ v ∈ range (2 ^ (t + 1)), |gfun B A l t v| =
      ∑ x : ZMod (2 ^ (t + 1)), ‖∑ j, (l j : ℂ) * pf t ((B j : ZMod (2 ^ (t + 1))) +
        ((u3 t ^ A j : (ZMod (2 ^ (t + 1)))ˣ) : ZMod (2 ^ (t + 1))) * x)‖ := by
    rw [← sum_range_zmod]
    refine sum_congr rfl fun v _ => ?_
    simp only [← fsg_eq_pf]
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1; simp [gfun]
  rw [hsum]
  have hN : (0 : ℝ) < ((2 ^ (t + 1) : ℕ) : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_right h6 hN.le
  rw [mul_comm ((((2 ^ (t + 1)) : ℕ) : ℝ))⁻¹, mul_assoc, inv_mul_cancel₀ hN.ne', mul_one] at this
  push_cast at this
  exact this

end Collatz
