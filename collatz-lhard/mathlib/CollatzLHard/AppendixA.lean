import Mathlib

/-!
# Appendix A: the deterministic steps

The coalescence estimate follows the pair `Y_t = 3^(p_t) X_t + Z_t` (gap `p_t ≥ 0`, displacement `Z_t`).  With
parities `x` of `X` and `y` of `Y`, one step gives `p' = p + y − x` and `2Z' = 3^y Z + y − 3^(p') x`.

* `disp_step`: `|Z'|/3^(p') ≤ (3^x |Z|/3^p + 1)/2`.
* `U_step`: for `U = √(|Z|/3^p)` this is the draft's `U' ≤ A U + 1` with `A = 3^(x/2)/√2`.
* `rho_lt_one`: the mean of `A` over a fair bit, `ρ = (1 + √3)/(2√2)`, is below one (it is about 0.966).
* `wait_halve`, `wait_low`, `wait_high`: at a positive gap level `j` with `Z` even, the two possible updates `Z/2`
  and `(3Z + 1 − 3^j)/2` lower the 2-adic valuation of `Z` by one while it is below `d_j = ν₂(3^j − 1)`, and once it is
  above `d_j` the second update gives valuation `d_j − 1`.  This is the deterministic core of the waiting-time bound
  `d_j + 3`.
-/

namespace Collatz

/-- **The displacement step.** -/
theorem disp_step (Z Z' : ℤ) (p p' x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (hp : p + y = p' + x)
    (hZ : 2 * Z' = 3 ^ y * Z + y - 3 ^ p' * x) :
    |(Z' : ℝ)| / 3 ^ p' ≤ ((3 : ℝ) ^ x * |(Z : ℝ)| / 3 ^ p + 1) / 2 := by
  have hZr : (2 : ℝ) * Z' = 3 ^ y * Z + y - 3 ^ p' * x := by exact_mod_cast hZ
  have h3p : (0 : ℝ) < 3 ^ p := by positivity
  have h3p' : (0 : ℝ) < 3 ^ p' := by positivity
  have hratio : (3 : ℝ) ^ y / 3 ^ p' = 3 ^ x / 3 ^ p := by
    rw [div_eq_div_iff h3p'.ne' h3p.ne', ← pow_add, ← pow_add]; congr 1; omega
  have hrest : |(y : ℝ) - 3 ^ p' * x| ≤ 3 ^ p' := by
    have h1 : (1 : ℝ) ≤ 3 ^ p' := one_le_pow₀ (by norm_num)
    interval_cases x <;> interval_cases y <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
  have : |(Z' : ℝ)| = |(3 : ℝ) ^ y * Z + (y - 3 ^ p' * x)| / 2 := by
    rw [← add_sub_assoc, ← hZr, abs_mul]; norm_num
  rw [this]
  have htri := abs_add_le ((3 : ℝ) ^ y * Z) (y - 3 ^ p' * x)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ y)] at htri
  rw [div_div, div_le_iff₀ (by positivity)]
  have e : ((3 : ℝ) ^ x * |(Z : ℝ)| / 3 ^ p + 1) / 2 * (2 * 3 ^ p') =
      3 ^ y * |(Z : ℝ)| + 3 ^ p' := by
    have : (3 : ℝ) ^ x / 3 ^ p * 3 ^ p' = 3 ^ y := by
      rw [← hratio]; field_simp
    calc ((3 : ℝ) ^ x * |(Z : ℝ)| / 3 ^ p + 1) / 2 * (2 * 3 ^ p')
        = (3 ^ x / 3 ^ p * 3 ^ p') * |(Z : ℝ)| + 3 ^ p' := by field_simp
      _ = _ := by rw [this]
  rw [e]; linarith

/-- **The draft's `U' ≤ A U + 1`.** -/
theorem U_step (Z Z' : ℤ) (p p' x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (hp : p + y = p' + x)
    (hZ : 2 * Z' = 3 ^ y * Z + y - 3 ^ p' * x) :
    Real.sqrt (|(Z' : ℝ)| / 3 ^ p') ≤
      Real.sqrt ((3 : ℝ) ^ x / 2) * Real.sqrt (|(Z : ℝ)| / 3 ^ p) + 1 := by
  have hd := disp_step Z Z' p p' x y hx hy hp hZ
  set U := Real.sqrt (|(Z : ℝ)| / 3 ^ p)
  have hU2 : U ^ 2 = |(Z : ℝ)| / 3 ^ p := Real.sq_sqrt (by positivity)
  have hA2 : Real.sqrt ((3 : ℝ) ^ x / 2) ^ 2 = 3 ^ x / 2 := Real.sq_sqrt (by positivity)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hA0 : 0 ≤ Real.sqrt ((3 : ℝ) ^ x / 2) := Real.sqrt_nonneg _
  calc |(Z' : ℝ)| / 3 ^ p' ≤ ((3 : ℝ) ^ x * |(Z : ℝ)| / 3 ^ p + 1) / 2 := hd
    _ = Real.sqrt ((3 : ℝ) ^ x / 2) ^ 2 * U ^ 2 + 1 / 2 := by rw [hA2, hU2]; ring
    _ ≤ (Real.sqrt ((3 : ℝ) ^ x / 2) * U + 1) ^ 2 := by nlinarith [mul_nonneg hA0 hU0]

/-- **`ρ < 1`.** -/
theorem rho_lt_one : (Real.sqrt (1 / 2) + Real.sqrt (3 / 2)) / 2 < 1 := by
  have h1 : Real.sqrt (1 / 2) < 0.71 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : Real.sqrt (3 / 2) < 1.23 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-! ## The valuation steps -/

/-- Exact power of two: `2^k ∣ z` and `2^(k+1) ∤ z`. -/
def ExactPow (k : ℕ) (z : ℤ) : Prop := (2 : ℤ) ^ k ∣ z ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ z

theorem wait_halve {k : ℕ} {Z : ℤ} (h : ExactPow (k + 1) Z) : ExactPow k (Z / 2) := by
  obtain ⟨⟨m, hm⟩, hn⟩ := h
  have hZ : Z / 2 = 2 ^ k * m := by rw [hm, pow_succ]; rw [show (2:ℤ) ^ k * 2 * m = 2 * (2 ^ k * m) by ring]; simp
  refine ⟨⟨m, hZ⟩, ?_⟩
  rintro ⟨n, hn'⟩
  apply hn; refine ⟨n, ?_⟩
  have : (2 : ℤ) ^ k * m = 2 ^ (k + 1) * n := hZ ▸ hn'
  rw [hm, pow_succ, pow_succ, pow_succ]
  rw [pow_succ] at this
  linear_combination 2 * this

theorem exactPow_add_of_lt {k : ℕ} {a b : ℤ} (ha : ExactPow k a) (hb : (2 : ℤ) ^ (k + 1) ∣ b) :
    ExactPow k (a + b) := by
  obtain ⟨⟨m, hm⟩, hn⟩ := ha
  refine ⟨dvd_add ⟨m, hm⟩ (dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hb), ?_⟩
  intro h; apply hn
  have := dvd_sub h hb; simpa using this

theorem exactPow_mul_three {k : ℕ} {Z : ℤ} (h : ExactPow k Z) : ExactPow k (3 * Z) := by
  obtain ⟨⟨m, hm⟩, hn⟩ := h
  refine ⟨⟨3 * m, by rw [hm]; ring⟩, ?_⟩
  intro h3; apply hn
  have hc : IsCoprime ((2 : ℤ) ^ (k + 1)) 3 := by
    apply IsCoprime.pow_left; rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  exact hc.dvd_of_dvd_mul_left h3

/-- Below `d_j`: the update `(3Z + 1 − 3^j)/2` lowers the valuation by one. -/
theorem wait_low {k D j : ℕ} {Z : ℤ} (hD : ExactPow D (1 - 3 ^ j)) (hk : k + 1 < D) (hZ : ExactPow (k + 1) Z) :
    ExactPow k ((3 * Z + 1 - 3 ^ j) / 2) := by
  apply wait_halve
  rw [add_sub_assoc]
  exact exactPow_add_of_lt (exactPow_mul_three hZ) (dvd_trans (pow_dvd_pow 2 (by omega)) hD.1)

/-- Above `d_j`: the update `(3Z + 1 − 3^j)/2` has valuation `d_j − 1`. -/
theorem wait_high {k D j : ℕ} {Z : ℤ} (hD : ExactPow (D + 1) (1 - 3 ^ j)) (hk : D + 1 < k)
    (hZ : (2 : ℤ) ^ k ∣ Z) : ExactPow D ((3 * Z + 1 - 3 ^ j) / 2) := by
  apply wait_halve
  rw [add_sub_assoc, add_comm (3 * Z)]
  exact exactPow_add_of_lt hD (dvd_trans (pow_dvd_pow 2 (by omega)) (dvd_mul_of_dvd_right hZ 3))

end Collatz
