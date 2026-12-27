import CollatzLHard.Chain
import CollatzLHard.Valuation

/-!
# Appendix A: one-step facts and the holding potential

* `cstep_even`, `cstep_odd_pos`, `cstep_odd_zero`: the four kinds of step.  With `Z` even the gap holds; with `Z`
  odd it moves up for `x = 0` and down for `x = 1` (at gap `0` both go up, the tie putting the even input first).
* `U_cstep`: the draft's `U' ≤ A U + 1` with `A = √(3^x/2)`, at every step (also at a tie, where `A = 1/√2`).
* `H p Z`: the **holding potential** at a positive level `p`, a bounded function of the 2-adic valuation of `Z`
  (`0` if `Z` is odd, `ν₂ Z` below `d_p = ν₂(3^p − 1)`, `d_p + 1` from there on).  `H_hold`: at every holding step it
  drops by at least one on average.  This is the draft's "the mean time through the next jump is at most `d_j + 3`",
  as a potential.
* `sum_d_le`: `Σ_{j ≤ M} d_j ≤ 3M`, from `d_j ≤ 2 + ν₂ j` and Legendre's `ν₂(M!) ≤ M`.
-/

namespace Collatz.Chain

open Finset

/-! ## The kinds of step -/

theorem zo_false {Z : ℤ} (h : zo Z = false) : Z % 2 = 0 := by unfold zo at h; simpa using h
theorem zo_true {Z : ℤ} (h : zo Z = true) : Z % 2 = 1 := by
  unfold zo at h; have := Int.emod_two_eq_zero_or_one Z; simp at h; omega

theorem cstep_even (p : ℕ) (Z : ℤ) (x : Bool) (h : zo Z = false) :
    cstep (p, Z) x = (p, if x then (3 * Z + 1 - 3 ^ p) / 2 else Z / 2) := by
  have ht : ¬ Tie p Z x := by unfold Tie; simp [h]
  cases x <;> simp [cstep, ht, h]

theorem cstep_odd_pos (p : ℕ) (Z : ℤ) (x : Bool) (h : zo Z = true) (hp : p ≠ 0) :
    cstep (p, Z) x = if x then (p - 1, (Z - 3 ^ (p - 1)) / 2) else (p + 1, (3 * Z + 1) / 2) := by
  have ht : ¬ Tie p Z x := by unfold Tie; simp [hp]
  cases x <;> simp [cstep, ht, h]

theorem cstep_odd_zero (Z : ℤ) (x : Bool) (h : zo Z = true) :
    cstep (0, Z) x = if x then (1, (1 - 3 * Z) / 2) else (1, (3 * Z + 1) / 2) := by
  cases x
  · have ht : ¬ Tie 0 Z false := by unfold Tie; simp
    simp [cstep, ht, h]
  · have ht : Tie 0 Z true := ⟨rfl, rfl, h⟩
    simp [cstep, ht]

/-! ## The displacement step -/

/-- `U = √(|Z| / 3^p)`. -/
noncomputable def U (q : ℕ × ℤ) : ℝ := Real.sqrt (|(q.2 : ℝ)| / 3 ^ q.1)

/-- The multiplier `A = √(3^x / 2)`. -/
noncomputable def Am (x : Bool) : ℝ := Real.sqrt ((3 : ℝ) ^ x.toNat / 2)

theorem U_nonneg (q : ℕ × ℤ) : 0 ≤ U q := Real.sqrt_nonneg _

theorem Am_le (x : Bool) : Real.sqrt (1 / 2) ≤ Am x := by
  unfold Am; apply Real.sqrt_le_sqrt
  cases x <;> norm_num

/-- **`U' ≤ A U + 1` at every step.** -/
theorem U_cstep (q : ℕ × ℤ) (x : Bool) : U (cstep q x) ≤ Am x * U q + 1 := by
  obtain ⟨p, Z⟩ := q
  by_cases ht : Tie p Z x
  · obtain ⟨rfl, rfl, hz⟩ := ht
    have hc : cstep (0, Z) true = (1, (1 - 3 * Z) / 2) := by simp [cstep, Tie, hz]
    rw [hc]
    have hz1 := zo_true hz
    have hZ : 2 * ((1 - 3 * Z) / 2) = 3 ^ 1 * (-Z) + (1 : ℕ) - 3 ^ 1 * (0 : ℕ) := by push_cast; omega
    have := U_step (-Z) ((1 - 3 * Z) / 2) 0 1 0 1 (by norm_num) (by norm_num) (by norm_num) hZ
    simp only [pow_zero, div_one, Int.cast_neg, abs_neg] at this
    unfold U
    calc Real.sqrt (|(((1 - 3 * Z) / 2 : ℤ) : ℝ)| / 3 ^ 1)
        ≤ Real.sqrt (1 / 2) * Real.sqrt |(Z : ℝ)| + 1 := by simpa using this
      _ ≤ Am true * Real.sqrt (|(Z : ℝ)| / 3 ^ 0) + 1 := by
          simp only [pow_zero, div_one]
          have := Am_le true
          have := Real.sqrt_nonneg |(Z : ℝ)|
          nlinarith
  · set y := xor x (zo Z)
    have hc : cstep (p, Z) x = (p + y.toNat - x.toNat,
        (3 ^ y.toNat * Z + y.toNat - 3 ^ (p + y.toNat - x.toNat) * x.toNat) / 2) := by
      simp [cstep, ht, y]
    have hp' : p + y.toNat = (p + y.toNat - x.toNat) + x.toNat := by
      unfold Tie at ht
      cases hx : x <;> cases hz : zo Z <;> simp_all [y] <;> omega
    have hev : (3 ^ y.toNat * Z + y.toNat - 3 ^ (p + y.toNat - x.toNat) * x.toNat) % 2 = 0 := by
      have h3 : ∀ k : ℕ, (3 : ℤ) ^ k % 2 = 1 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ, Int.mul_emod, ih]; rfl
      have m1 : (3 ^ y.toNat * Z) % 2 = Z % 2 := by rw [Int.mul_emod, h3]; simp
      have m2 : (3 ^ (p + y.toNat - x.toNat) * (x.toNat : ℤ)) % 2 = (x.toNat : ℤ) % 2 := by
        rw [Int.mul_emod, h3]; simp
      have hyx : (y.toNat : ℤ) % 2 = ((x.toNat : ℤ) + Z) % 2 := by
        have hz0 := @zo_false Z; have hz1 := @zo_true Z
        cases hx : x <;> cases hz : zo Z <;> simp [y, hx, hz] at hz0 hz1 ⊢ <;> omega
      omega
    rw [hc]
    have hZ : 2 * ((3 ^ y.toNat * Z + y.toNat - 3 ^ (p + y.toNat - x.toNat) * x.toNat) / 2) =
        3 ^ y.toNat * Z + (y.toNat : ℕ) - 3 ^ (p + y.toNat - x.toNat) * (x.toNat : ℕ) := by
      push_cast; omega
    have := U_step Z _ p _ x.toNat y.toNat (Bool.toNat_le _) (Bool.toNat_le _) hp' hZ
    exact this

/-- `E A = ρ`. -/
theorem Am_avg : (Am false + Am true) / 2 = (Real.sqrt (1 / 2) + Real.sqrt (3 / 2)) / 2 := by
  simp [Am]

/-! ## Valuations -/

/-- `d_p = ν₂(3^p − 1)`. -/
noncomputable def d (p : ℕ) : ℕ := multiplicity 2 (3 ^ p - 1)

theorem exactPow_d {p : ℕ} (hp : p ≠ 0) : ExactPow (d p) (1 - 3 ^ p : ℤ) := by
  have hpos : 0 < 3 ^ p - 1 := by
    have : 1 < 3 ^ p := Nat.one_lt_pow hp (by norm_num)
    omega
  have hf : FiniteMultiplicity 2 (3 ^ p - 1) := Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, hpos⟩
  have h1 : 2 ^ d p ∣ 3 ^ p - 1 := pow_multiplicity_dvd _ _
  have h2 : ¬ 2 ^ (d p + 1) ∣ 3 ^ p - 1 := hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  have hc : ((3 ^ p - 1 : ℕ) : ℤ) = 3 ^ p - 1 := by
    have : 1 ≤ 3 ^ p := Nat.one_le_pow _ _ (by norm_num)
    push_cast [this]; ring
  refine ⟨?_, ?_⟩
  · rw [show (1 - 3 ^ p : ℤ) = -(3 ^ p - 1) by ring, dvd_neg, ← hc]; exact_mod_cast h1
  · rw [show (1 - 3 ^ p : ℤ) = -(3 ^ p - 1) by ring, dvd_neg, ← hc]; exact_mod_cast h2

theorem d_pos {p : ℕ} (hp : p ≠ 0) : 1 ≤ d p := by
  have hpos : 0 < 3 ^ p - 1 := by
    have : 1 < 3 ^ p := Nat.one_lt_pow hp (by norm_num)
    omega
  have hf : FiniteMultiplicity 2 (3 ^ p - 1) := Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, hpos⟩
  unfold d; rw [← hf.pow_dvd_iff_le_multiplicity, pow_one]
  have : (3 ^ p) % 2 = 1 := by rw [Nat.pow_mod]; simp
  omega

theorem d_le (p : ℕ) (hp : p ≠ 0) : d p ≤ 2 + multiplicity 2 p := by
  rcases Nat.even_or_odd p with he | ho
  · unfold d; rw [mult_three_pow_sub_one_even hp he]
  · unfold d; rw [mult_three_pow_sub_one_odd ho]; omega

theorem d_zero : d 0 = 0 := by simp [d]

/-- Legendre: `Σ_{1 ≤ j ≤ M} ν₂ j = ν₂(M!) ≤ M`. -/
theorem sum_mult_le (M : ℕ) : ∑ j ∈ range M, multiplicity 2 (j + 1) ≤ M := by
  have key : ∀ M, ∑ j ∈ range M, multiplicity 2 (j + 1) = multiplicity 2 M.factorial := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih, Nat.factorial_succ, mul_comm,
        multiplicity_mul Nat.prime_two.prime (Nat.finiteMultiplicity_iff.mpr ⟨by norm_num,
          Nat.mul_pos (Nat.factorial_pos M) (Nat.succ_pos M)⟩)]
  rw [key]
  have := Nat.Prime.sub_one_mul_multiplicity_factorial (n := M) Nat.prime_two
  simp only [show 2 - 1 = 1 by rfl, one_mul] at this
  omega

theorem sum_d_le (M : ℕ) : ∑ j ∈ range M, d (j + 1) ≤ 3 * M := by
  calc ∑ j ∈ range M, d (j + 1) ≤ ∑ j ∈ range M, (2 + multiplicity 2 (j + 1)) :=
        sum_le_sum fun j _ => d_le _ (Nat.succ_ne_zero j)
    _ = 2 * M + ∑ j ∈ range M, multiplicity 2 (j + 1) := by rw [sum_add_distrib]; simp [mul_comm]
    _ ≤ 3 * M := by have := sum_mult_le M; omega

/-- The crude bound `d_p ≤ 2p`. -/
theorem d_le_two_mul (p : ℕ) : d p ≤ 2 * p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [d_zero]
  · have h1 := d_le p hp.ne'
    have h2 : multiplicity 2 p ≤ p := by
      have hf : FiniteMultiplicity 2 p := Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, hp⟩
      have := pow_multiplicity_dvd 2 p
      have hle := Nat.le_of_dvd hp this
      have : multiplicity 2 p < 2 ^ multiplicity 2 p := Nat.lt_two_pow_self
      omega
    rcases Nat.lt_or_ge p 2 with h | h
    · interval_cases p
      have : multiplicity 2 1 = 0 := by simp
      unfold d; simp
    · omega

/-! ## The holding potential -/

/-- `ν₂` on the integers (`0` at `0`). -/
noncomputable def v2 (Z : ℤ) : ℕ := multiplicity 2 Z

theorem v2_of_exact {k : ℕ} {Z : ℤ} (h : ExactPow k Z) : v2 Z = k := multiplicity_eq_of_dvd_of_not_dvd h.1 h.2

theorem exists_exact {Z : ℤ} : ∀ D : ℕ, ¬ (2 : ℤ) ^ D ∣ Z → ∃ k < D, ExactPow k Z := by
  intro D
  induction D with
  | zero => intro h; simp at h
  | succ D ih =>
    intro h
    by_cases hD : (2 : ℤ) ^ D ∣ Z
    · exact ⟨D, Nat.lt_succ_self _, hD, h⟩
    · obtain ⟨k, hk, hk'⟩ := ih hD; exact ⟨k, by omega, hk'⟩

/-- **The holding potential.** -/
noncomputable def H (p : ℕ) (Z : ℤ) : ℕ :=
  if p = 0 then 0 else if (2 : ℤ) ^ d p ∣ Z then d p + 1 else v2 Z

theorem H_hi {p : ℕ} {Z : ℤ} (hp : p ≠ 0) (h : (2 : ℤ) ^ d p ∣ Z) : H p Z = d p + 1 := by simp [H, hp, h]

theorem H_ex {p k : ℕ} {Z : ℤ} (hp : p ≠ 0) (h : ExactPow k Z) (hk : k < d p) : H p Z = k := by
  have : ¬ (2 : ℤ) ^ d p ∣ Z := fun hd => h.2 (dvd_trans (pow_dvd_pow 2 (by omega)) hd)
  simp [H, hp, this, v2_of_exact h]

theorem H_le (p : ℕ) (Z : ℤ) : H p Z ≤ d p + 1 := by
  unfold H
  split_ifs with h1 h2
  · omega
  · omega
  · obtain ⟨k, hk, hk'⟩ := exists_exact _ h2
    rw [v2_of_exact hk']; omega

theorem H_odd {p : ℕ} {Z : ℤ} (hz : zo Z = true) : H p Z = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [H]
  · apply H_ex hp.ne' _ (d_pos hp.ne')
    refine ⟨by simp, ?_⟩
    have := zo_true hz
    rw [zero_add, pow_one]; omega

theorem exact_add {k : ℕ} {a b : ℤ} (ha : ExactPow k a) (hb : ExactPow k b) : (2 : ℤ) ^ (k + 1) ∣ a + b := by
  obtain ⟨⟨m, rfl⟩, hm⟩ := ha
  obtain ⟨⟨n, rfl⟩, hn⟩ := hb
  have hm' : m % 2 = 1 := by
    by_contra h; apply hm; rw [pow_succ]; exact mul_dvd_mul_left _ (by omega)
  have hn' : n % 2 = 1 := by
    by_contra h; apply hn; rw [pow_succ]; exact mul_dvd_mul_left _ (by omega)
  rw [← mul_add, pow_succ]; exact mul_dvd_mul_left _ (by omega)

/-- **The holding step**: at a positive level with `Z` even, the two updates `Z/2` and `(3Z + 1 − 3^p)/2` lower the
holding potential by at least one on average. -/
theorem H_hold {p : ℕ} {Z : ℤ} (hp : p ≠ 0) (hz : zo Z = false) :
    H p (Z / 2) + H p ((3 * Z + 1 - 3 ^ p) / 2) + 2 ≤ 2 * H p Z := by
  have hD := exactPow_d hp
  have hd1 := d_pos hp
  have hZ2 : (2 : ℤ) ∣ Z := Int.dvd_of_emod_eq_zero (zo_false hz)
  obtain ⟨D', hD'⟩ : ∃ D', d p = D' + 1 := ⟨d p - 1, by omega⟩
  by_cases hhi : (2 : ℤ) ^ d p ∣ Z
  · rw [H_hi hp hhi]
    by_cases hhi' : (2 : ℤ) ^ (d p + 1) ∣ Z
    · -- valuation above `d_p` (or `Z = 0`)
      have h1 : H p (Z / 2) = d p + 1 := by
        apply H_hi hp
        apply EuclideanDomain.dvd_div_of_mul_dvd
        rwa [← pow_succ']
      have h2 : H p ((3 * Z + 1 - 3 ^ p) / 2) = D' := by
        apply H_ex hp _ (by omega)
        rw [hD'] at hD hhi'
        exact wait_high (k := D' + 2) (D := D') (j := p) hD (by omega) hhi'
      omega
    · -- valuation exactly `d_p`
      have hex : ExactPow (d p) Z := ⟨hhi, hhi'⟩
      rw [hD'] at hex
      have h1 : H p (Z / 2) = D' := H_ex hp (wait_halve hex) (by omega)
      have h2 := H_le p ((3 * Z + 1 - 3 ^ p) / 2)
      omega
  · obtain ⟨k, hk, hex⟩ := exists_exact _ hhi
    rw [H_ex hp hex hk]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      rcases k with _ | k'
      · exfalso; apply hex.2; simpa using hZ2
      · exact ⟨k', rfl⟩
    have h1 : H p (Z / 2) = k' := H_ex hp (wait_halve hex) (by omega)
    have h2 : H p ((3 * Z + 1 - 3 ^ p) / 2) = k' := H_ex hp (wait_low hD hk hex) (by omega)
    omega

/-! ## The mean over one step -/

/-- The mean of `f` after one step of the pair. -/
noncomputable def Pv (f : ℕ × ℤ → ℝ) (q : ℕ × ℤ) : ℝ := (f (cstep q false) + f (cstep q true)) / 2

theorem Pv_even (f : ℕ × ℤ → ℝ) (p : ℕ) (Z : ℤ) (h : zo Z = false) :
    Pv f (p, Z) = (f (p, Z / 2) + f (p, (3 * Z + 1 - 3 ^ p) / 2)) / 2 := by
  simp [Pv, cstep_even p Z _ h]

theorem Pv_odd_pos (f : ℕ × ℤ → ℝ) (p : ℕ) (Z : ℤ) (h : zo Z = true) (hp : p ≠ 0) :
    Pv f (p, Z) = (f (p + 1, (3 * Z + 1) / 2) + f (p - 1, (Z - 3 ^ (p - 1)) / 2)) / 2 := by
  simp [Pv, cstep_odd_pos p Z _ h hp]

theorem Pv_odd_zero (f : ℕ × ℤ → ℝ) (Z : ℤ) (h : zo Z = true) :
    Pv f (0, Z) = (f (1, (3 * Z + 1) / 2) + f (1, (1 - 3 * Z) / 2)) / 2 := by
  simp [Pv, cstep_odd_zero Z _ h]

theorem Pv_mono {f g : ℕ × ℤ → ℝ} (h : ∀ q, f q ≤ g q) (q : ℕ × ℤ) : Pv f q ≤ Pv g q := by
  unfold Pv; linarith [h (cstep q false), h (cstep q true)]

/-- The mean of `U` after one step: `E U' ≤ ρ U + 1`. -/
theorem Pv_U (q : ℕ × ℤ) : Pv U q ≤ (Real.sqrt (1 / 2) + Real.sqrt (3 / 2)) / 2 * U q + 1 := by
  unfold Pv
  have h1 := U_cstep q false; have h2 := U_cstep q true
  have e : Am false + Am true = Real.sqrt (1 / 2) + Real.sqrt (3 / 2) := by
    have := Am_avg; linarith
  nlinarith [U_nonneg q]

/-! ## The Green function of the gap walk -/

/-- The weight at level `j`: two plus the holding bounds of the neighbouring levels. -/
noncomputable def w (j : ℕ) : ℝ := 2 + d (j - 1) + d (j + 1)

theorem w_ge (j : ℕ) : 2 ≤ w j := by
  unfold w
  have := (Nat.cast_nonneg (d (j - 1)) : (0 : ℝ) ≤ _); have := (Nat.cast_nonneg (d (j + 1)) : (0 : ℝ) ≤ _)
  linarith

/-- `G_M(p) = Σ_{1 ≤ i ≤ M} 2 min(p, i) w(i)`. -/
noncomputable def G (M p : ℕ) : ℝ := ∑ j ∈ range M, 2 * (min p (j + 1) : ℕ) * w (j + 1)

theorem G_nonneg (M p : ℕ) : 0 ≤ G M p := by
  unfold G; exact sum_nonneg fun j _ => by have := w_ge (j + 1); positivity

theorem G_zero (M : ℕ) : G M 0 = 0 := by simp [G]

/-- **`−ΔG = w`** on `1 ≤ p ≤ M`. -/
theorem G_lap (M n : ℕ) (hn : n + 1 ≤ M) : G M n + G M (n + 2) = 2 * G M (n + 1) - 2 * w (n + 1) := by
  have key : ∀ j : ℕ, (min n (j + 1) : ℕ) + (min (n + 2) (j + 1) : ℕ) =
      2 * (min (n + 1) (j + 1) : ℕ) - (if n = j then 1 else 0 : ℝ) := by
    intro j
    split_ifs with h
    · have e : min n (j + 1) + min (n + 2) (j + 1) + 1 = 2 * min (n + 1) (j + 1) := by omega
      have hc := congrArg (Nat.cast : ℕ → ℝ) e
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hc
      linarith
    · have e : min n (j + 1) + min (n + 2) (j + 1) = 2 * min (n + 1) (j + 1) := by omega
      have hc := congrArg (Nat.cast : ℕ → ℝ) e
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc
      linarith
  unfold G
  rw [← sum_add_distrib]
  have : ∀ j ∈ range M, 2 * ((min n (j + 1) : ℕ) : ℝ) * w (j + 1) + 2 * ((min (n + 2) (j + 1) : ℕ) : ℝ) * w (j + 1)
      = 2 * (2 * ((min (n + 1) (j + 1) : ℕ) : ℝ) * w (j + 1)) - 2 * (if n = j then w (j + 1) else 0) := by
    intro j _
    have := key j
    split_ifs at this ⊢
    · linear_combination (2 * w (j + 1)) * this
    · linear_combination (2 * w (j + 1)) * this
  rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_eq]
  simp [show n ∈ range M by simp; omega]

theorem sum_w_le (M : ℕ) : ∑ j ∈ range M, w (j + 1) ≤ 8 * M + 3 := by
  have h1 : ∑ j ∈ range M, (d j : ℝ) ≤ 3 * M := by
    have : ∑ j ∈ range M, d j ≤ 3 * M := by
      calc ∑ j ∈ range M, d j ≤ ∑ j ∈ range (M + 1), d j := sum_le_sum_of_subset (by simp)
        _ = ∑ j ∈ range M, d (j + 1) + d 0 := sum_range_succ' _ _
        _ ≤ 3 * M := by rw [d_zero]; have := sum_d_le M; omega
    exact_mod_cast this
  have h2 : ∑ j ∈ range M, (d (j + 2) : ℝ) ≤ 3 * M + 3 := by
    have : ∑ j ∈ range M, d (j + 2) ≤ 3 * M + 3 := by
      calc ∑ j ∈ range M, d (j + 2) ≤ ∑ j ∈ range (M + 1), d (j + 1) := by
            rw [sum_range_succ']; simp
        _ ≤ 3 * (M + 1) := sum_d_le _
        _ = 3 * M + 3 := by ring
    exact_mod_cast this
  unfold w
  simp only [Nat.add_sub_cancel, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  linarith

theorem G_le (M p : ℕ) : G M p ≤ 2 * p * (8 * M + 3) := by
  unfold G
  calc ∑ j ∈ range M, 2 * ((min p (j + 1) : ℕ) : ℝ) * w (j + 1) ≤ ∑ j ∈ range M, 2 * (p : ℝ) * w (j + 1) := by
        apply sum_le_sum; intro j _
        have := w_ge (j + 1)
        have : ((min p (j + 1) : ℕ) : ℝ) ≤ p := by exact_mod_cast min_le_left _ _
        nlinarith
    _ = 2 * p * ∑ j ∈ range M, w (j + 1) := by rw [mul_sum]
    _ ≤ 2 * p * (8 * M + 3) := by
        have := sum_w_le M; have : (0 : ℝ) ≤ 2 * p := by positivity
        nlinarith

/-! ## The excursion-time potential -/

/-- `G_M(p) + H_p(Z) + k p / M`: pays one per step of an excursion below level `M`, and `k` on reaching `M`. -/
noncomputable def Exc (M k : ℕ) (q : ℕ × ℤ) : ℝ := G M q.1 + H q.1 q.2 + k * q.1 / M

theorem Exc_nonneg (M k : ℕ) (q : ℕ × ℤ) : 0 ≤ Exc M k q := by
  unfold Exc; have := G_nonneg M q.1; positivity

theorem Exc_zero (M k : ℕ) (Z : ℤ) : Exc M k (0, Z) = 0 := by simp [Exc, G_zero, H]

/-- **The excursion-time drift**: below level `M`, one step costs one. -/
theorem Exc_drift (M k p : ℕ) (Z : ℤ) (hp : p ≠ 0) (hpM : p + 1 ≤ M) :
    1 + Pv (Exc M k) (p, Z) ≤ Exc M (k + 1) (p, Z) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  cases hz : zo Z
  · rw [Pv_even _ p Z hz]
    have := H_hold hp hz
    have h' : (H p (Z / 2) : ℝ) + H p ((3 * Z + 1 - 3 ^ p) / 2) + 2 ≤ 2 * H p Z := by exact_mod_cast this
    unfold Exc; simp only
    have : (k : ℝ) * p / M ≤ ((k + 1 : ℕ) : ℝ) * p / M := by
      apply div_le_div_of_nonneg_right _ hM.le; push_cast; nlinarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
    linarith
  · rw [Pv_odd_pos _ p Z hz hp]
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hlap := G_lap M n (by omega)
    have h1 := H_le (n + 1 + 1) ((3 * Z + 1) / 2)
    have h2 := H_le n ((Z - 3 ^ n) / 2)
    have h1' : (H (n + 1 + 1) ((3 * Z + 1) / 2) : ℝ) ≤ d (n + 2) + 1 := by exact_mod_cast h1
    have h2' : (H n ((Z - 3 ^ n) / 2) : ℝ) ≤ d n + 1 := by exact_mod_cast h2
    have h0 : H (n + 1) Z = 0 := H_odd hz
    unfold Exc; simp only [h0, Nat.cast_zero, add_zero]
    have hw : w (n + 1) = 2 + d n + d (n + 2) := by simp [w]
    have e : ((k : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) / M + (k : ℝ) * (n : ℝ) / M) / 2 = (k : ℝ) * ((n + 1 : ℕ) : ℝ) / M := by
      field_simp; push_cast; ring
    have : (k : ℝ) * ((n + 1 : ℕ) : ℝ) / M ≤ ((k + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / M := by
      apply div_le_div_of_nonneg_right _ hM.le; push_cast; nlinarith
    rw [show n + 1 + 1 = n + 2 by ring] at e h1' ⊢
    linarith

end Collatz.Chain
