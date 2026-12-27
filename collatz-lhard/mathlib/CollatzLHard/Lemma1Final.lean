import CollatzLHard.Lemma1Explicit

/-!
# Lemma 1, as stated in the draft, from estimate (1)

`Coalescence C₀` is estimate (1): for every horizon `t` and shift `c`, the fraction of residues `x mod 2^(t+1)` whose
trajectories from `x` and `x + c` have not met with equal odd counts by time `t` is at most
`C₀ √((1 + log(2 + c))/(t + 1))`.

`lemma1`: **assuming estimate (1)**, there is `K` such that with `L(w) = 4^(K(⌊log₂ w⌋ + 1))` (even, `w^O(1)`, and
independent of `C`) the following holds for every `C` and all large `w`: for `1 ≤ m ≤ w` records `b_i + 3^(a_i) H`
with integer offsets, `0 ≤ a_i ≤ w^C` and `|a_i − a_j| > L`, the convex hull of the centred odd-count vectors of the
residues `H mod 2^L` with `0.4L ≤ u_i ≤ 0.6L` contains the closed ball of radius `w^(−4)` about zero.

The proof instantiates `lemma1_explicit` with `s = ⌊log₂ w⌋ + 1` (so `w < 2^s ≤ 2w`), `t = Ks`, `W = 4^(t−1)`,
`L = 4W`, `Q = 2^(18s)`, `M = 2^(t+1−16s)`, `T` = the odd frequencies of absolute value at most `M`, `α² = 0.99` and
`β = w^(−3)`, and checks the numerical hypotheses.
-/

namespace Collatz

open Finset

open Classical in
/-- **Estimate (1)** of the draft (balanced coalescence), as a hypothesis. -/
def Coalescence (C0 : ℝ) : Prop :=
  ∀ t c : ℕ, ((univ.filter (fun x : ZMod (2 ^ (t + 1)) => ¬ Meets t x.val c)).card : ℝ) / ((2 ^ (t + 1) : ℕ) : ℝ) ≤
    C0 * Real.sqrt ((1 + Real.log (2 + c)) / (t + 1))

/-- The odd frequencies of absolute value at most `M`. -/
def lowfreq (t M : ℕ) : Finset (ZMod (2 ^ (t + 1))) :=
  univ.filter (fun h : ZMod (2 ^ (t + 1)) => h.valMinAbs.natAbs ≤ M ∧ Odd h.valMinAbs)

theorem card_lowfreq_le (t M : ℕ) : ((lowfreq t M).card : ℝ) ≤ 2 * M + 1 := by
  have h : (lowfreq t M).card ≤ (Icc (-(M : ℤ)) M).card := by
    apply card_le_card_of_injOn (fun h => h.valMinAbs)
    · intro h hh
      simp only [lowfreq, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hh
      simp only [coe_Icc, Set.mem_Icc]
      omega
    · intro x _ y _ hxy; exact ZMod.valMinAbs_inj.mp hxy
  rw [Int.card_Icc] at h
  have : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast] at h
  exact_mod_cast h

/-- The Fourier claim from estimate (1). -/
theorem fourier_input (C0 : ℝ) (hC0 : 0 ≤ C0) (hcoal : Coalescence C0) (t Q M : ℕ) (hQ : 0 < Q)
    (hQM : 2 ^ (t + 1) ≤ Q * M) :
    1 - 4 * (C0 * Real.sqrt ((1 + Real.log (2 + Q)) / (t + 1))) ≤ mass (pf t) (lowfreq t M) := by
  classical
  apply lemma1_fourier_claim t Q M hQ hQM
  intro c hc
  refine (hcoal t c).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC0
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (2 : ℝ) + c ≤ 2 + Q := by have : (c : ℝ) ≤ Q := by exact_mod_cast hc.le
                                   linarith
  have := Real.log_le_log (by positivity) this
  linarith

/-! ## The numerical checks -/

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith

/-- The Fourier claim reaches mass `0.99` once `K ≥ 3.2·10⁶ C₀²`. -/
theorem delta_small (C0 : ℝ) (hC0 : 0 ≤ C0) (K s : ℕ) (hs : 1 ≤ s) (hK : 3200000 * C0 ^ 2 ≤ K) (hK1 : 1 ≤ K) :
    C0 * Real.sqrt ((1 + Real.log (2 + ((2 ^ (18 * s) : ℕ) : ℝ))) / ((K * s : ℕ) + 1)) ≤ 1 / 400 := by
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hlog : Real.log (2 + ((2 ^ (18 * s) : ℕ) : ℝ)) ≤ 18 * s + 1 := by
    have h1 : (2 : ℝ) + ((2 ^ (18 * s) : ℕ) : ℝ) ≤ 2 ^ (18 * s + 1) := by
      push_cast
      have : (2 : ℝ) ≤ 2 ^ (18 * s) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (18 * s) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ]; linarith
    calc Real.log (2 + ((2 ^ (18 * s) : ℕ) : ℝ)) ≤ Real.log (2 ^ (18 * s + 1)) :=
          Real.log_le_log (by positivity) h1
      _ = (18 * s + 1 : ℕ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ (18 * s + 1 : ℕ) * 1 := mul_le_mul_of_nonneg_left log_two_le_one (by positivity)
      _ = 18 * s + 1 := by push_cast; ring
  have hratio : (1 + Real.log (2 + ((2 ^ (18 * s) : ℕ) : ℝ))) / ((K * s : ℕ) + 1) ≤ 20 / K := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ K)
    push_cast at h2 ⊢
    nlinarith
  have hsq : C0 * Real.sqrt ((1 + Real.log (2 + ((2 ^ (18 * s) : ℕ) : ℝ))) / ((K * s : ℕ) + 1)) =
      Real.sqrt (C0 ^ 2 * ((1 + Real.log (2 + ((2 ^ (18 * s) : ℕ) : ℝ))) / ((K * s : ℕ) + 1))) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC0]
  rw [hsq, show (1 : ℝ) / 400 = Real.sqrt (1 / 160000) by
    rw [show (1 : ℝ) / 160000 = (1 / 400) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  calc C0 ^ 2 * ((1 + Real.log (2 + ((2 ^ (18 * s) : ℕ) : ℝ))) / ((K * s : ℕ) + 1)) ≤ C0 ^ 2 * (20 / K) :=
        mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
    _ ≤ 1 / 160000 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

theorem sq_le_two_pow (s : ℕ) : s * s ≤ 2 ^ (8 * s) := by
  have h := Nat.lt_two_pow_self (n := s)
  calc s * s ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul h.le h.le
    _ = 2 ^ (2 * s) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (8 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The integer core of the reaching inequality. -/
theorem reach_nat (C K s u r : ℕ) (hs : 288 * (C + 2 * K + 8) ≤ s) (hr : 16 * s + r = u + 3) :
    2 * (9 * (C + 2 * K + 8) * s * 2 ^ (8 * s + r + u + 3)) ≤ 4 ^ (u + 1) := by
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (8 * s)) _ (by positivity)
  have e1 : 2 ^ (8 * s + r + u + 3) * 2 ^ (8 * s) = 2 ^ (2 * u + 6) := by
    rw [← pow_add]; congr 1; omega
  have e2 : 4 ^ (u + 1) * 2 ^ (8 * s) = 2 ^ (2 * u + 2) * 2 ^ (8 * s) := by
    rw [show 4 = 2 ^ 2 by rfl, ← pow_mul]; ring_nf
  rw [e2]
  have e3 : 2 * (9 * (C + 2 * K + 8) * s * 2 ^ (8 * s + r + u + 3)) * 2 ^ (8 * s) =
      (288 * (C + 2 * K + 8) * s) * 2 ^ (2 * u + 2) := by
    rw [mul_assoc, mul_assoc, mul_assoc, e1]; rw [show 2 * u + 6 = (2 * u + 2) + 4 by omega, pow_add]; ring
  rw [e3, mul_comm (2 ^ (2 * u + 2))]
  apply Nat.mul_le_mul_right
  calc 288 * (C + 2 * K + 8) * s ≤ s * s := Nat.mul_le_mul_right _ hs
    _ ≤ 2 ^ (8 * s) := sq_le_two_pow s

/-- The reaching hypothesis of `lemma1_explicit` for the chosen parameters. -/
theorem reach_ok (C K s u r m w : ℕ) (hw : w < 2 ^ s) (hm : m ≤ w) (hs : 288 * (C + 2 * K + 8) ≤ s)
    (ht : K * s = u + 2) (hr : 16 * s + r = u + 3) (Ecard : ℝ) (hE0 : 0 ≤ Ecard)
    (hE : Ecard ≤ 3 * 2 ^ r * (w : ℝ) ^ 6) :
    (m : ℝ) ^ 2 * ((Nat.log 2 (w ^ C + 2 * 4 ^ (u + 1)) + 4) * (Ecard *
      (((2 * 4 ^ (u + 1) : ℕ) : ℝ) / ((2 ^ u : ℕ) : ℝ) + 4 * Real.sqrt ((2 * 4 ^ (u + 1) : ℕ) : ℝ)))) ≤
      ((4 ^ (u + 1) : ℕ) : ℝ) / 2 := by
  -- the bracket
  have hb1 : ((2 * 4 ^ (u + 1) : ℕ) : ℝ) / ((2 ^ u : ℕ) : ℝ) = 2 ^ (u + 3) := by
    rw [div_eq_iff (by positivity)]; push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_succ']; congr 1; ring
  have hb2 : Real.sqrt ((2 * 4 ^ (u + 1) : ℕ) : ℝ) ≤ 2 ^ (u + 2) := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hbr : ((2 * 4 ^ (u + 1) : ℕ) : ℝ) / ((2 ^ u : ℕ) : ℝ) + 4 * Real.sqrt ((2 * 4 ^ (u + 1) : ℕ) : ℝ) ≤
      3 * 2 ^ (u + 3) := by
    rw [hb1]
    have : (4 : ℝ) * 2 ^ (u + 2) = 2 * 2 ^ (u + 3) := by ring
    linarith
  -- the logarithm
  have hD : w ^ C + 2 * 4 ^ (u + 1) < 2 ^ (C * s + 2 * u + 5) := by
    have h1 : w ^ C ≤ 2 ^ (C * s) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hw.le C
    have h2 : 2 ^ (C * s) ≤ 2 ^ (C * s + 2 * u + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 * 4 ^ (u + 1) ≤ 2 ^ (C * s + 2 * u + 3) := by
      rw [show 4 = 2 ^ 2 by rfl, ← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (C * s + 2 * u + 5) = 4 * 2 ^ (C * s + 2 * u + 3) := by
      rw [show C * s + 2 * u + 5 = (C * s + 2 * u + 3) + 2 by ring, pow_add]; ring
    rw [this]
    generalize 2 ^ (C * s + 2 * u + 3) = X at h2 h3 ⊢
    generalize 2 * 4 ^ (u + 1) = Y at h3 ⊢
    have : 0 < 2 ^ (C * s) := by positivity
    omega
  have hlog : Nat.log 2 (w ^ C + 2 * 4 ^ (u + 1)) + 4 ≤ (C + 2 * K + 8) * s := by
    have := Nat.log_lt_of_lt_pow (by positivity) hD
    have hs1 : 1 ≤ s := by omega
    nlinarith
  have hlogr : ((Nat.log 2 (w ^ C + 2 * 4 ^ (u + 1)) : ℝ) + 4) ≤ ((C + 2 * K + 8) * s : ℕ) := by
    exact_mod_cast hlog
  -- the other factors
  have hwr : (w : ℝ) ≤ 2 ^ s := by exact_mod_cast hw.le
  have hm2 : (m : ℝ) ^ 2 ≤ 2 ^ (2 * s) := by
    have : (m : ℝ) ≤ 2 ^ s := le_trans (by exact_mod_cast hm) hwr
    calc (m : ℝ) ^ 2 ≤ (2 ^ s) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      _ = 2 ^ (2 * s) := by rw [← pow_mul, mul_comm]
  have hE' : Ecard ≤ 3 * 2 ^ r * 2 ^ (6 * s) := by
    refine hE.trans ?_
    have : (w : ℝ) ^ 6 ≤ 2 ^ (6 * s) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hwr 6
    have : (0 : ℝ) ≤ 3 * 2 ^ r := by positivity
    nlinarith
  have hnat := reach_nat C K s u r hs hr
  have hnatr : (2 : ℝ) * (9 * (C + 2 * K + 8) * s * 2 ^ (8 * s + r + u + 3)) ≤ ((4 ^ (u + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc (m : ℝ) ^ 2 * ((Nat.log 2 (w ^ C + 2 * 4 ^ (u + 1)) + 4) * (Ecard *
        (((2 * 4 ^ (u + 1) : ℕ) : ℝ) / ((2 ^ u : ℕ) : ℝ) + 4 * Real.sqrt ((2 * 4 ^ (u + 1) : ℕ) : ℝ))))
      ≤ 2 ^ (2 * s) * (((C + 2 * K + 8) * s : ℕ) * ((3 * 2 ^ r * 2 ^ (6 * s)) * (3 * 2 ^ (u + 3)))) := by
        gcongr
    _ = 9 * (C + 2 * K + 8) * s * 2 ^ (8 * s + r + u + 3) := by
        push_cast; rw [show 8 * s + r + u + 3 = 2 * s + r + 6 * s + (u + 3) by ring, pow_add, pow_add, pow_add]
        ring
    _ ≤ ((4 ^ (u + 1) : ℕ) : ℝ) / 2 := by linarith

/-- The last numerical hypothesis of `lemma1_explicit`, with `ρ = w^(−4)`, `α² = 0.99`, `β = w^(−3)`. -/
theorem num_ok (K s u m w : ℕ) (hw8 : 8 ≤ w) (hm1 : 1 ≤ m) (hm : m ≤ w) (hw : w < 2 ^ s) (ht : K * s = u + 2)
    (hK : 17 ≤ K) (hs1 : 1 ≤ s) :
    2 * (1 / (w : ℝ) ^ 4) + 2 * m ^ 2 * ((4 ^ (u + 2) : ℕ) : ℝ) * Real.exp (-((4 ^ (u + 2) : ℕ) : ℝ) / 50) <
      (Real.sqrt (99 / 100) / Real.sqrt m - 1 / (w : ℝ) ^ 3 * Real.sqrt m) ^ 2 / Real.sqrt m / 4 := by
  have hw0 : (8 : ℝ) ≤ w := by exact_mod_cast hw8
  have hwpos : (0 : ℝ) < w := by linarith
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmw : (m : ℝ) ≤ w := by exact_mod_cast hm
  set q := Real.sqrt m with hq
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr hmr
  have hqq : q * q = m := Real.mul_self_sqrt (by linarith)
  have hqm : q ≤ m := by nlinarith
  have hα : (99 / 100 : ℝ) ≤ Real.sqrt (99 / 100) := Real.le_sqrt_of_sq_le (by norm_num)
  -- η ≥ 1/(4w²)
  have hx : 1 / (2 * q) ≤ Real.sqrt (99 / 100) / q - 1 / (w : ℝ) ^ 3 * q := by
    have h1 : (m : ℝ) / w ^ 3 ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (64 : ℝ) ≤ w ^ 2 := by nlinarith
      nlinarith [pow_pos hwpos 2]
    have e : Real.sqrt (99 / 100) / q - 1 / (w : ℝ) ^ 3 * q = (Real.sqrt (99 / 100) - m / w ^ 3) / q := by
      field_simp; rw [← hqq]; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hη : 1 / (16 * (w : ℝ) ^ 2) ≤
      (Real.sqrt (99 / 100) / q - 1 / (w : ℝ) ^ 3 * q) ^ 2 / q / 4 := by
    have h2 : (1 / (2 * q)) ^ 2 ≤ (Real.sqrt (99 / 100) / q - 1 / (w : ℝ) ^ 3 * q) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hx 2
    have h3 : 1 / (16 * (w : ℝ) ^ 2) ≤ (1 / (2 * q)) ^ 2 / q / 4 := by
      rw [div_pow, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : q ^ 3 ≤ (w : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc _ ≤ (1 / (2 * q)) ^ 2 / q / 4 := h3
      _ ≤ _ := by gcongr
  -- ρ term
  have hρ : 2 * (1 / (w : ℝ) ^ 4) ≤ 1 / (32 * (w : ℝ) ^ 2) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (64 : ℝ) ≤ w ^ 2 := by nlinarith
    nlinarith [pow_pos hwpos 2]
  -- the Hoeffding term
  set L : ℝ := ((4 ^ (u + 2) : ℕ) : ℝ) with hL
  have hLbig : (48000000 : ℝ) < L := by
    have : (4 : ℕ) ^ 17 ≤ 4 ^ (u + 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have : ((4 ^ 17 : ℕ) : ℝ) ≤ L := by rw [hL]; exact_mod_cast this
    norm_num at this; linarith
  have hw4 : (w : ℝ) ^ 4 ≤ L := by
    have : w ^ 4 ≤ 4 ^ (u + 2) := by
      calc w ^ 4 ≤ (2 ^ s) ^ 4 := Nat.pow_le_pow_left hw.le 4
        _ = 4 ^ (2 * s) := by rw [← pow_mul, show 4 = 2 ^ 2 by rfl, ← pow_mul]; ring_nf
        _ ≤ 4 ^ (u + 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [hL]; exact_mod_cast this
  have hL0 : 0 < L := by linarith
  have hexp : 64 * (w : ℝ) ^ 4 * L < Real.exp (L / 50) := by
    have h1 := Real.pow_div_factorial_le_exp (L / 50) (by positivity) 3
    have h2 : 64 * (w : ℝ) ^ 4 * L ≤ 64 * L * L := by nlinarith
    have h3 : 64 * L * L < (L / 50) ^ 3 / (Nat.factorial 3 : ℝ) := by
      simp only [Nat.factorial]; norm_num
      have := mul_pos (mul_pos hL0 hL0) (sub_pos.mpr hLbig)
      nlinarith
    linarith
  have hhoef : 2 * m ^ 2 * L * Real.exp (-L / 50) < 1 / (32 * (w : ℝ) ^ 2) := by
    have hm2 : (m : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by linarith) hmw 2
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
    have h5 : (m : ℝ) ^ 2 * w ^ 2 ≤ w ^ 2 * w ^ 2 := mul_le_mul_of_nonneg_right hm2 (by positivity)
    have : 2 * (m : ℝ) ^ 2 * L * (32 * w ^ 2) ≤ 64 * (w : ℝ) ^ 4 * L := by
      nlinarith [mul_le_mul_of_nonneg_right h5 hL0.le]
    nlinarith [Real.exp_pos (L / 50)]
  have : 1 / (32 * (w : ℝ) ^ 2) + 1 / (32 * (w : ℝ) ^ 2) = 1 / (16 * (w : ℝ) ^ 2) := by field_simp; ring
  linarith

/-! ## Lemma 1 -/

/-- The block length `L(w) = 4^(K(⌊log₂ w⌋ + 1))`: even, polynomial in `w`, independent of `C`. -/
def Lw (K w : ℕ) : ℕ := 4 ^ (K * (Nat.log 2 w + 1))

/-- **Lemma 1** (steering separated exponents), for integer offsets, from estimate (1). -/
theorem lemma1 (C0 : ℝ) (hC0 : 0 ≤ C0) (hcoal : Coalescence C0) :
    ∃ K : ℕ, 17 ≤ K ∧ ∀ C : ℕ, ∃ w0 : ℕ, ∀ w, w0 ≤ w → ∀ {m : ℕ} (b : Fin m → ℤ) (a : Fin m → ℕ), 1 ≤ m → m ≤ w →
      (∀ i, a i ≤ w ^ C) → (∀ i j, i ≠ j → (Lw K w : ℤ) < |(a i : ℤ) - a j|) →
      Metric.closedBall 0 (1 / (w : ℝ) ^ 4) ⊆
        convexHull ℝ (uvec b a (Lw K w) '' {H | H < 2 ^ Lw K w ∧ Permitted b a (Lw K w) H}) := by
  refine ⟨max 17 ⌈3200000 * C0 ^ 2⌉₊, le_max_left _ _, fun C => ⟨2 ^ (288 * (C + 2 * max 17 ⌈3200000 * C0 ^ 2⌉₊ + 8)), ?_⟩⟩
  intro w hw0 m b a hm1 hm ha hsep
  set K := max 17 ⌈3200000 * C0 ^ 2⌉₊ with hKdef
  have hK17 : 17 ≤ K := le_max_left _ _
  have hKC : 3200000 * C0 ^ 2 ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 17 _)
  set e := 288 * (C + 2 * K + 8) with he
  have hw8 : 8 ≤ w := by
    have : 8 ≤ 2 ^ e := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set s := Nat.log 2 w + 1 with hsdef
  have hw : w < 2 ^ s := Nat.lt_pow_succ_log_self (by norm_num) w
  have hes : e ≤ Nat.log 2 w := Nat.le_log_of_pow_le one_lt_two hw0
  have hs : 288 * (C + 2 * K + 8) ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hKs : 17 * s ≤ K * s := Nat.mul_le_mul_right s hK17
  set u := K * s - 2 with hu
  have ht : K * s = u + 2 := by omega
  set r := K * s + 1 - 16 * s with hrdef
  have hr : 16 * s + r = u + 3 := by omega
  have hLw : Lw K w = 4 ^ (u + 2) := by rw [Lw, ← hsdef, ht]
  rw [hLw]
  rw [hLw] at hsep
  -- the frequencies and the Fourier input
  set T := lowfreq (K * s) (2 ^ r) with hT
  have hTodd : ∀ h ∈ T, Odd h.valMinAbs := fun h hh => (mem_filter.mp hh).2.2
  have hfour := fourier_input C0 hC0 hcoal (K * s) (2 ^ (18 * s)) (2 ^ r) (by positivity) (by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have hδ := delta_small C0 hC0 K s hs1 hKC (by omega)
  have hα : Real.sqrt (99 / 100) ^ 2 ≤ mass (pf (K * s)) T := by
    rw [Real.sq_sqrt (by norm_num)]; linarith
  -- the exceptional set
  set β : ℝ := 1 / (w : ℝ) ^ 3 with hβ
  have hw8r : (8 : ℝ) ≤ w := by exact_mod_cast hw8
  have hwpos : (0 : ℝ) < w := by linarith
  have hE : ((Eset (K * s) T (β ^ 2)).card : ℝ) ≤ 3 * 2 ^ r * (w : ℝ) ^ 6 := by
    have h1 := card_Eset_le (K * s) T hTodd (β ^ 2)
    have h2 := card_lowfreq_le (K * s) (2 ^ r)
    have h3 : ((Eset (K * s) T (β ^ 2)).card : ℝ) * β ^ 2 ≤ 3 * 2 ^ r := by
      refine h1.trans (h2.trans ?_); push_cast
      have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      linarith
    have hb2 : β ^ 2 * (w : ℝ) ^ 6 = 1 := by rw [hβ]; field_simp
    calc ((Eset (K * s) T (β ^ 2)).card : ℝ) = ((Eset (K * s) T (β ^ 2)).card : ℝ) * β ^ 2 * (w : ℝ) ^ 6 := by
          rw [mul_assoc, hb2, mul_one]
      _ ≤ 3 * 2 ^ r * (w : ℝ) ^ 6 := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hreach := reach_ok C K s u r m w hw hm hs ht hr _ (by positivity) hE
  have hnum := num_ok K s u m w hw8 hm1 hm hw ht hK17 hs1
  -- apply the explicit lemma
  refine lemma1_explicit b a (by omega) (K * s) (by omega) T (α := Real.sqrt (99 / 100)) (β := β)
    (Real.sqrt_nonneg _) hα (by positivity) (4 ^ (u + 1)) (4 ^ (u + 2)) (w ^ C + 2 * 4 ^ (u + 1)) (by positivity)
    ?_ ?_ ?_ ?_ (1 / (w : ℝ) ^ 4) (by positivity) ?_
  · -- 2W + t ≤ L
    have h1 := Nat.lt_pow_self (n := u + 1) (a := 4) (by norm_num)
    rw [ht, pow_succ 4 (u + 1)]
    generalize 4 ^ (u + 1) = X at *
    omega
  · -- separation
    intro i j hij
    have h1 := hsep i j hij
    have hai := ha i
    have haj := ha j
    have e4 : ((4 ^ (u + 2) : ℕ) : ℤ) = 2 * ((2 * 4 ^ (u + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [e4] at h1
    refine ⟨by push_cast at h1 ⊢; linarith [abs_nonneg ((a i : ℤ) - a j)], ?_⟩
    have : |(a i : ℤ) - a j| ≤ (w ^ C : ℕ) := by
      rw [abs_le]; constructor <;> push_cast <;> [skip; skip] <;>
        · have : ((a i : ℕ) : ℤ) ≤ ((w ^ C : ℕ) : ℤ) := by exact_mod_cast hai
          have : ((a j : ℕ) : ℤ) ≤ ((w ^ C : ℕ) : ℤ) := by exact_mod_cast haj
          push_cast at *; omega
    push_cast at this ⊢; linarith
  · -- β√m ≤ α/√m
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm1)
    rw [le_div_iff₀ hsm, mul_assoc, Real.mul_self_sqrt (by positivity)]
    have hα9 : (99 / 100 : ℝ) ≤ Real.sqrt (99 / 100) := Real.le_sqrt_of_sq_le (by norm_num)
    have hmw : (m : ℝ) ≤ w := by exact_mod_cast hm
    have h64 : (64 : ℝ) * m ≤ (w : ℝ) ^ 3 := by
      have hw2 : (64 : ℝ) ≤ (w : ℝ) ^ 2 := by
        calc (64 : ℝ) = 8 * 8 := by norm_num
          _ ≤ (w : ℝ) * w := mul_le_mul hw8r hw8r (by norm_num) hwpos.le
          _ = (w : ℝ) ^ 2 := by ring
      have h1 : (64 : ℝ) * w ≤ (w : ℝ) ^ 2 * w := mul_le_mul_of_nonneg_right hw2 hwpos.le
      have h2 : (w : ℝ) ^ 2 * w = (w : ℝ) ^ 3 := by ring
      linarith
    have : β * m ≤ 1 / 64 := by
      rw [hβ, one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  · -- the reaching inequality
    exact hreach
  · exact hnum

end Collatz
