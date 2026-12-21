import CollatzLHard.PairChain
import CollatzLHard.Probability

/-!
# Lemma 1, "Reaching good differences"

* `exists_exact_val`: `3^(A₁) − 3^(A₂)` is exactly divisible by `2^κ` with `1 ≤ κ ≤ 2 + log₂ |A₁ − A₂|`.
* `srw_eq`: the walk's occupation time is `Σ_{r<n} Pr(d + S_r ∈ S)`, with the binomial law of `S_r` (`prw`).
* `prw_residue_le`: for `S = {x : x mod P ∈ E}` and `P = 2m`, `Pr(d + S_r ∈ S) ≤ |E| (1/m + 2/√(r+1))`, from the
  residue-class bound for binomial coefficients.
* `pair_occ_le`: **the occupation bound for one pair of records.**  If `n < |A₁ − A₂|` and `|A₁ − A₂| + n ≤ Dmax`, the
  expected number of times `s < n` at which `A₁ − A₂ mod P ∈ E` is at most
  `(log₂ Dmax + 4) |E| (n/m + 4√n)`.
-/

namespace Collatz

open Finset

/-! ## The valuation of `3^(A₁) − 3^(A₂)` -/

theorem mult_le_log (d : ℕ) (hd : 0 < d) : multiplicity 2 d ≤ Nat.log 2 d :=
  Nat.le_log_of_pow_le one_lt_two (Nat.le_of_dvd hd (pow_multiplicity_dvd 2 d))

theorem exact_val_nat (d : ℕ) (hd : 0 < d) :
    ∃ κ, Ex κ (((3 ^ d - 1 : ℕ)) : ℤ) ∧ 1 ≤ κ ∧ κ ≤ 2 + Nat.log 2 d := by
  have hpos : 0 < 3 ^ d - 1 := by
    have : 3 ≤ 3 ^ d := Nat.le_self_pow hd.ne' 3
    omega
  have hfin : FiniteMultiplicity 2 (3 ^ d - 1) := Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, hpos⟩
  refine ⟨multiplicity 2 (3 ^ d - 1), ⟨?_, ?_⟩, ?_⟩
  · have := Int.natCast_dvd_natCast.mpr (pow_multiplicity_dvd 2 (3 ^ d - 1))
    push_cast at this ⊢; exact this
  · intro h
    apply hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    have : ((2 ^ (multiplicity 2 (3 ^ d - 1) + 1) : ℕ) : ℤ) ∣ ((3 ^ d - 1 : ℕ) : ℤ) := by push_cast; exact h
    exact Int.natCast_dvd_natCast.mp this
  · rcases Nat.even_or_odd d with he | ho
    · rw [mult_three_pow_sub_one_even hd.ne' he]
      have := mult_le_log d hd
      omega
    · rw [mult_three_pow_sub_one_odd ho]; omega

theorem exists_exact_val (A1 A2 : ℕ) (h : A1 ≠ A2) :
    ∃ κ, Ex κ ((3 : ℤ) ^ A1 - 3 ^ A2) ∧ 1 ≤ κ ∧ κ ≤ 2 + Nat.log 2 (((A1 : ℤ) - A2).natAbs) := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · obtain ⟨κ, hκ, h1, h2⟩ := exact_val_nat (A2 - A1) (by omega)
    refine ⟨κ, ?_, h1, by rwa [show ((A1 : ℤ) - A2).natAbs = A2 - A1 by omega]⟩
    have e : (3 : ℤ) ^ A1 - 3 ^ A2 = -(3 ^ A1 * ((3 ^ (A2 - A1) - 1 : ℕ) : ℤ)) := by
      have : 1 ≤ 3 ^ (A2 - A1) := Nat.one_le_pow _ _ (by norm_num)
      push_cast [this]
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hlt.le]; ring
    rw [e]; exact Ex_neg (Ex_three_mul hκ)
  · obtain ⟨κ, hκ, h1, h2⟩ := exact_val_nat (A1 - A2) (by omega)
    refine ⟨κ, ?_, h1, by rwa [show ((A1 : ℤ) - A2).natAbs = A1 - A2 by omega]⟩
    have e : (3 : ℤ) ^ A1 - 3 ^ A2 = 3 ^ A2 * ((3 ^ (A1 - A2) - 1 : ℕ) : ℤ) := by
      have : 1 ≤ 3 ^ (A1 - A2) := Nat.one_le_pow _ _ (by norm_num)
      push_cast [this]
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hlt.le]; ring
    rw [e]; exact Ex_three_mul hκ

/-! ## The simple walk -/

/-- `Pr(d + S_r ∈ S)` for the simple random walk `S_r`. -/
noncomputable def prw (S : ℤ → Prop) [DecidablePred S] (r : ℕ) (d : ℤ) : ℝ :=
  (∑ k ∈ range (r + 1), (Nat.choose r k : ℝ) * if S (d + 2 * k - r) then 1 else 0) / 2 ^ r

theorem prw_succ (S : ℤ → Prop) [DecidablePred S] (r : ℕ) (d : ℤ) :
    prw S (r + 1) d = (prw S r (d + 1) + prw S r (d - 1)) / 2 := by
  unfold prw
  set f : ℕ → ℝ := fun k => if S (d + 2 * k - (r + 1 : ℕ)) then 1 else 0 with hf
  have hsum : ∑ k ∈ range (r + 1 + 1), (Nat.choose (r + 1) k : ℝ) * f k =
      ∑ k ∈ range (r + 1), (Nat.choose r k : ℝ) * f (k + 1) + ∑ k ∈ range (r + 1), (Nat.choose r k : ℝ) * f k := by
    rw [sum_range_succ']
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right, Nat.cast_one,
      one_mul]
    have h1 := sum_range_succ' (fun k => (Nat.choose r k : ℝ) * f k) (r + 1)
    rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
      Nat.cast_one, one_mul] at h1
    linarith
  have hf1 : ∀ k : ℕ, f (k + 1) = if S ((d + 1) + 2 * k - r) then 1 else 0 := by
    intro k; simp only [hf]; congr 2; push_cast; ring
  have hf0 : ∀ k : ℕ, f k = if S ((d - 1) + 2 * k - r) then 1 else 0 := by
    intro k; simp only [hf]; congr 2; push_cast; ring
  simp only [hf] at hsum
  rw [hsum]
  simp only [hf] at hf1 hf0
  simp only [hf1, hf0]
  rw [pow_succ]; ring

theorem srw_eq (S : ℤ → Prop) [DecidablePred S] : ∀ n d, srw S n d = ∑ r ∈ range n, prw S r d := by
  intro n
  induction n with
  | zero => intro d; simp [srw]
  | succ n ih =>
    intro d
    rw [srw, ih, ih, sum_range_succ', ← sum_add_distrib, sum_div]
    simp only [prw_succ]
    rw [add_comm]; congr 1
    simp [prw]

theorem eq_of_emod (m : ℕ) (d e : ℤ) (r k : ℕ) (h : (d + 2 * k - r) % (2 * m : ℕ) = e) :
    k % m = Int.toNat (((e - d + r) / 2) % m) := by
  have hb := Int.emod_def (d + 2 * k - r) ((2 * m : ℕ) : ℤ)
  set q := (d + 2 * k - r) / ((2 * m : ℕ) : ℤ)
  rw [h] at hb
  have e1 : e - d + r = 2 * ((k : ℤ) - m * q) := by push_cast at hb; linarith
  rw [e1, Int.mul_ediv_cancel_left _ (by norm_num), sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
  have : ((k % m : ℕ) : ℤ) = (k : ℤ) % m := by push_cast; rfl
  rw [← this, Int.toNat_natCast]

theorem prw_residue_le (m : ℕ) (hm : 0 < m) (E : Finset ℕ) (r : ℕ) (d : ℤ) :
    prw (fun x => Int.toNat (x % (2 * m : ℕ)) ∈ E) r d ≤ E.card * (1 / m + 2 / Real.sqrt (r + 1)) := by
  unfold prw
  have hind : ∀ k : ℕ, (if Int.toNat ((d + 2 * k - r) % (2 * m : ℕ)) ∈ E then (1 : ℝ) else 0) ≤
      ∑ e ∈ E, if (d + 2 * k - r) % (2 * m : ℕ) = e then (1 : ℝ) else 0 := by
    intro k
    split_ifs with hk
    · have hnn : 0 ≤ (d + 2 * k - r) % (2 * m : ℕ) := Int.emod_nonneg _ (by positivity)
      refine le_trans ?_ (single_le_sum (s := E)
        (f := fun e : ℕ => if (d + 2 * k - r) % (2 * m : ℕ) = ((e : ℕ) : ℤ) then (1 : ℝ) else 0)
        (fun e _ => by split_ifs <;> norm_num) hk)
      exact le_of_eq (ite_eq_left_iff.mpr fun h => absurd (Int.toNat_of_nonneg hnn).symm h).symm
    · exact sum_nonneg fun e _ => by split_ifs <;> norm_num
  have hstep : ∑ k ∈ range (r + 1), (Nat.choose r k : ℝ) *
      (if Int.toNat ((d + 2 * k - r) % (2 * m : ℕ)) ∈ E then 1 else 0) ≤
      ∑ e ∈ E, ∑ k ∈ (range (r + 1)).filter (fun k => k % m = Int.toNat (((e - d + r) / 2) % m)),
        (Nat.choose r k : ℝ) := by
    calc _ ≤ ∑ k ∈ range (r + 1), (Nat.choose r k : ℝ) *
          ∑ e ∈ E, (if (d + 2 * k - r) % (2 * m : ℕ) = e then (1 : ℝ) else 0) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hind k) (by positivity)
      _ = ∑ e ∈ E, ∑ k ∈ range (r + 1), (Nat.choose r k : ℝ) *
          (if (d + 2 * k - r) % (2 * m : ℕ) = e then (1 : ℝ) else 0) := by
          simp only [mul_sum]; rw [sum_comm]
      _ ≤ _ := by
          refine sum_le_sum fun e _ => ?_
          rw [sum_filter]
          refine sum_le_sum fun k _ => ?_
          split_ifs with h1 h2
          · simp
          · exact absurd (eq_of_emod m d e r k h1) h2
          · simp
          · simp
  have hbin : ∀ e ∈ E, ∑ k ∈ (range (r + 1)).filter (fun k => k % m = Int.toNat (((e - d + r) / 2) % m)),
      (Nat.choose r k : ℝ) ≤ 2 ^ r / m + 2 * (2 ^ r / Real.sqrt (r + 1)) :=
    fun e _ => binomial_residue_le r m _ hm
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  rw [div_le_iff₀ h2r]
  calc _ ≤ _ := hstep
    _ ≤ ∑ _e ∈ E, (2 ^ r / m + 2 * (2 ^ r / Real.sqrt (r + 1))) := sum_le_sum hbin
    _ = E.card * (1 / m + 2 / Real.sqrt (r + 1)) * 2 ^ r := by
        rw [sum_const, nsmul_eq_mul]; ring

theorem sum_inv_sqrt_le (n : ℕ) : ∑ r ∈ range n, 1 / Real.sqrt (r + 1) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt n ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
    have hsq' : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
    have key : 1 / Real.sqrt ((n : ℝ) + 1) ≤ 2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
      rw [div_le_iff₀ hs]
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    push_cast
    linarith

theorem srw_residue_le (m : ℕ) (hm : 0 < m) (E : Finset ℕ) (n : ℕ) (d : ℤ) :
    srw (fun x => Int.toNat (x % (2 * m : ℕ)) ∈ E) n d ≤ E.card * (n / m + 4 * Real.sqrt n) := by
  rw [srw_eq]
  have h1 : ∑ r ∈ range n, prw (fun x => Int.toNat (x % (2 * m : ℕ)) ∈ E) r d ≤
      ∑ r ∈ range n, (E.card : ℝ) * (1 / m + 2 / Real.sqrt (r + 1)) :=
    sum_le_sum fun r _ => prw_residue_le m hm E r d
  have h2 : ∑ r ∈ range n, (E.card : ℝ) * (1 / m + 2 / Real.sqrt (r + 1)) =
      E.card * (n / m) + 2 * E.card * ∑ r ∈ range n, 1 / Real.sqrt (r + 1) := by
    simp only [mul_add, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun r _ => by ring
  have h3 := sum_inv_sqrt_le n
  have hE : (0 : ℝ) ≤ E.card := by positivity
  rw [h2] at h1
  nlinarith

/-! ## The occupation bound for one pair -/

/-- **The occupation bound for one pair of records.** -/
theorem pair_occ_le (m : ℕ) (hm : 0 < m) (E : Finset ℕ) (n Dmax : ℕ) (σ : PS)
    (h1 : (n : ℤ) < |pD σ|) (h2 : |pD σ| + n ≤ Dmax) :
    occ pstep (fun σ => Int.toNat (pD σ % (2 * m : ℕ)) ∈ E) n σ ≤
      (Nat.log 2 Dmax + 4) * (E.card * (n / m + 4 * Real.sqrt n)) := by
  set I : ℕ → Set PS := fun k => {σ | (k : ℤ) < |pD σ| ∧ |pD σ| + k ≤ Dmax}
  have hI : ∀ k σ β, σ ∈ I (k + 1) → pstep σ β ∈ I k := by
    intro k σ β hσ
    obtain ⟨a1, a2⟩ := hσ
    obtain ⟨b1, b2⟩ := pD_step_near σ β
    push_cast at a1 a2
    refine ⟨?_, ?_⟩ <;>
    · rcases abs_cases (pD σ) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
        rcases abs_cases (pD (pstep σ β)) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1] at a1 a2 <;>
        simp only [e2] <;> omega
  have hw : ∀ k σ, σ ∈ I k → wait pstep pdis k σ ≤ (Nat.log 2 Dmax + 4 : ℕ) := by
    intro k σ hσ
    rcases k with _ | k
    · simp [wait]; positivity
    obtain ⟨a1, a2⟩ := hσ
    have hne : σ.A1 ≠ σ.A2 := by
      intro h; simp [pD, h] at a1; omega
    obtain ⟨κ, hκ, hκ1, hκ2⟩ := exists_exact_val σ.A1 σ.A2 hne
    have hlog : Nat.log 2 (((σ.A1 : ℤ) - σ.A2).natAbs) ≤ Nat.log 2 Dmax := by
      apply Nat.log_mono_right
      have : |pD σ| ≤ Dmax := by omega
      simp only [pD] at this; rw [Int.abs_eq_natAbs] at this; omega
    have := wait_le (k + 1) σ κ hκ hκ1
    have : (κ : ℝ) + 2 ≤ (Nat.log 2 Dmax + 4 : ℕ) := by exact_mod_cast (by omega : κ + 2 ≤ Nat.log 2 Dmax + 4)
    linarith
  have := occ_le_srw pstep pdis pD (fun x => Int.toNat (x % (2 * m : ℕ)) ∈ E) pdis_moves pagree
    (Nat.log 2 Dmax + 4 : ℕ) (by positivity) I hI hw n σ ⟨h1, h2⟩
  refine this.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (srw_residue_le m hm E n (pD σ)) (by positivity)

end Collatz
