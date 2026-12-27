import CollatzLHard.Reaching
import CollatzLHard.Parity

/-!
# Section 6: the two-label readout and the packing identity

* `readout`: **the two-label readout.**  For records `X = b + 3^a H` and `Y = c + 3^d H` with `a ≠ d`, there is
  `j ≤ 2 + log₂ |a − d|` such that for either desired bit `β` some residue `h` modulo `2^(j+1)` makes the parity of
  `X` at time `j` equal to `β` and that of `Y` equal to `1 − β`, for every `H ≡ h`.  (One of `H = 0, 1` makes the
  valuation `j` of `X − Y` at most `ν₂(3^a − 3^d)`; the first `j` branches then agree and the parities at time `j`
  are opposite; adding `2^j` to `H` flips both.)
* `packing`: unrolling the substitutions `H_j = r_j + 2^(k_j) g^(s_j) H_(j+1)` (with `g = 3⁻¹` in `ZMod (2^(K+1))`)
  gives `H₀ = Σ_j 2^(K_j) g^(S_j) r_j + 2^(K_m) g^(S_m) H_m`; and the parity after `K` steps depends only on the
  residue modulo `2^(K+1)` (`par_Tn_mod`), so a seed is any representative of the packed sum.
-/

namespace Collatz

open Finset

/-- Exact valuation `v` of `x − y` makes the parities agree for `v` steps and differ at step `v`. -/
theorem par_differ : ∀ (v : ℕ) (x y : ℤ), Ex v (x - y) → par (Tn v x) ≠ par (Tn v y) := by
  intro v
  induction v with
  | zero =>
    intro x y h
    simp only [Tn]
    have h2 := h.2; simp only [zero_add, pow_one] at h2
    unfold par; split_ifs <;> omega
  | succ v ih =>
    intro x y h
    have hev : (2 : ℤ) ∣ x - y := (dvd_pow_self 2 (by omega)).trans h.1
    have hp : par x = par y := by unfold par; split_ifs <;> omega
    have e : 2 * (T x - T y) = 3 ^ par x * (x - y) := by
      have h1 := two_T x; have h2 := two_T y; rw [← hp] at h2; linear_combination h1 - h2
    exact ih (T x) (T y) (halve_exact e h)

/-- Adding `2^j · (odd)` flips the parity at time `j`. -/
theorem par_flip_odd (j : ℕ) (x o : ℤ) (ho : o % 2 = 1) : par (Tn j (x + 2 ^ j * o)) = 1 - par (Tn j x) := by
  rw [Tn_shift]
  apply par_add_odd' _ _
  rw [Int.mul_emod, three_pow_mod2, ho]; rfl

/-- **The two-label readout.** -/
theorem readout (b c : ℤ) (a d : ℕ) (had : a ≠ d) :
    ∃ j, j ≤ 2 + Nat.log 2 (((a : ℤ) - d).natAbs) ∧ ∀ β : ℕ, β ≤ 1 → ∃ h : ℤ, ∀ k : ℤ,
      par (Tn j (b + 3 ^ a * (h + 2 ^ (j + 1) * k))) = β ∧
      par (Tn j (c + 3 ^ d * (h + 2 ^ (j + 1) * k))) = 1 - β := by
  obtain ⟨κ, hκ, hκ1, hκ2⟩ := exists_exact_val a d had
  -- one of `H = 0, 1` gives valuation at most `κ`
  set D : ℤ → ℤ := fun H => (b + 3 ^ a * H) - (c + 3 ^ d * H) with hD
  have hD1 : D 1 = D 0 + ((3 : ℤ) ^ a - 3 ^ d) := by simp only [hD]; ring
  obtain ⟨H0, j, hH0, hj, hjk⟩ : ∃ H0 : ℤ, ∃ j, (H0 = 0 ∨ H0 = 1) ∧ Ex j (D H0) ∧ j ≤ κ := by
    -- the valuation of `D 0` or `D 1` is at most `κ`
    by_cases h0 : (2 : ℤ) ^ (κ + 1) ∣ D 0
    · exact ⟨1, κ, Or.inr rfl, by rw [hD1]; rw [add_comm]; exact Ex_add_of_dvd hκ h0, le_refl _⟩
    · have hex : ∃ i, ¬ (2 : ℤ) ^ (i + 1) ∣ D 0 := ⟨κ, h0⟩
      classical
      refine ⟨0, Nat.find hex, Or.inl rfl, ⟨?_, Nat.find_spec hex⟩, Nat.find_min' hex h0⟩
      rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hpos
      · rw [hz]; simp
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        push Not at this; rwa [Nat.sub_add_cancel hpos] at this
  refine ⟨j, hjk.trans hκ2, fun β hβ => ?_⟩
  have hdiff : par (Tn j (b + 3 ^ a * H0)) ≠ par (Tn j (c + 3 ^ d * H0)) := par_differ j _ _ hj
  have hle1 := par_le (Tn j (b + 3 ^ a * H0))
  have hle2 := par_le (Tn j (c + 3 ^ d * H0))
  -- the residue: `H0` or `H0 + 2^j`
  have hshift : ∀ (h : ℤ) (k : ℤ) (e : ℤ) (n : ℕ), e + 3 ^ n * (h + 2 ^ (j + 1) * k) =
      (e + 3 ^ n * h) + 2 ^ (j + 1) * (3 ^ n * k) := by intros; ring
  have hfl : ∀ (e : ℤ) (n : ℕ), par (Tn j (e + 3 ^ n * (H0 + 2 ^ j))) = 1 - par (Tn j (e + 3 ^ n * H0)) := by
    intro e n
    rw [show e + 3 ^ n * (H0 + 2 ^ j) = (e + 3 ^ n * H0) + 2 ^ j * 3 ^ n by ring]
    exact par_flip_odd j _ _ (three_pow_mod2 n)
  by_cases hβ' : par (Tn j (b + 3 ^ a * H0)) = β
  · refine ⟨H0, fun k => ?_⟩
    rw [hshift, hshift, par_Tn_mod, par_Tn_mod]
    exact ⟨hβ', by omega⟩
  · refine ⟨H0 + 2 ^ j, fun k => ?_⟩
    rw [hshift, hshift, par_Tn_mod, par_Tn_mod, hfl, hfl]
    omega

/-! ## Packing -/

/-- **The packing identity**: unrolling the substitutions `H_j = r_j + 2^(k_j) g^(s_j) H_(j+1)`. -/
theorem packing {R : Type*} [CommRing R] (g : R) (k s : ℕ → ℕ) (r H : ℕ → R)
    (hsub : ∀ j, H j = r j + 2 ^ k j * g ^ s j * H (j + 1)) :
    ∀ m, H 0 = ∑ j ∈ range m, 2 ^ (∑ i ∈ range j, k i) * g ^ (∑ i ∈ range j, s i) * r j +
      2 ^ (∑ i ∈ range m, k i) * g ^ (∑ i ∈ range m, s i) * H m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, hsub m, sum_range_succ, sum_range_succ, sum_range_succ, pow_add, pow_add]
    ring

/-- The seed only matters modulo `2^(K+1)`: the parity after `K` steps of `3^a H₀` is that of any representative. -/
theorem seed_mod (K a : ℕ) (H y : ℤ) (h : H ≡ y [ZMOD 2 ^ (K + 1)]) :
    par (Tn K (3 ^ a * H)) = par (Tn K (3 ^ a * y)) := by
  obtain ⟨q, hq⟩ := (Int.modEq_iff_dvd.mp h.symm)
  rw [show (3 : ℤ) ^ a * H = 3 ^ a * y + 2 ^ (K + 1) * (3 ^ a * q) by
    rw [show H = y + 2 ^ (K + 1) * q by linarith]; ring, par_Tn_mod]

end Collatz
