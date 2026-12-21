import Mathlib

/-!
# Counting tools for the probabilistic steps

All probability in the draft is over finitely many fair bits, so it is counting.

* `chernoff_count`: among the `2^L` bit strings of length `L`, at most `2^L exp(−2a²/L)` have at least `L/2 + a`
  ones (Hoeffding's inequality for fair bits).  Used for the count bounds `0.4L ≤ u_i ≤ 0.6L` in Lemma 1 and for the
  merge step in Section 5.
* `centralBinom_sq_le`: `C(2n, n)² (2n + 1) ≤ 16ⁿ`, i.e. the largest binomial probability of a fair walk of `2n`
  steps is at most `1/√(2n+1)`.  This is the "central binomial coefficient bound" of Lemma 1's occupation estimate.
* `bias_gain`, `bias_density`: the biased step of Lemma 1.  With density `1 − sgn g` against uniform, where `g` is
  antiperiodic (`g(v + a) = −g v`), the density averages to one on each pair `{v, v + a}` (so the low bits stay
  uniform), and the expected value of `−g/2` is half the mean of `|g|`.
-/

namespace Collatz

open Finset

/-- Number of ones. -/
noncomputable def ones {L : ℕ} (x : Fin L → Bool) : ℝ := ∑ i, if x i then (1 : ℝ) else 0

theorem sum_exp_prod (L : ℕ) (s : ℝ) :
    ∑ x : Fin L → Bool, Real.exp (s * (ones x - L / 2)) = (2 * Real.cosh (s / 2)) ^ L := by
  have h1 : ∀ x : Fin L → Bool, Real.exp (s * (ones x - L / 2)) =
      ∏ i, Real.exp (s * ((if x i then (1 : ℝ) else 0) - 1 / 2)) := by
    intro x
    rw [← Real.exp_sum]; congr 1
    simp only [ones, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin L) (b : Bool) => Real.exp (s * ((if b then (1 : ℝ) else 0) - 1 / 2)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.sum_bool, Real.cosh_eq]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  ring_nf

/-- **Hoeffding for fair bits, by counting.** -/
theorem chernoff_count (L : ℕ) (hL : 0 < L) (a : ℝ) (ha : 0 ≤ a) :
    ((univ.filter (fun x : Fin L → Bool => (L : ℝ) / 2 + a ≤ ones x)).card : ℝ) ≤
      2 ^ L * Real.exp (-2 * a ^ 2 / L) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set s : ℝ := 4 * a / L with hs
  have hs0 : 0 ≤ s := by positivity
  have hind : ((univ.filter (fun x : Fin L → Bool => (L : ℝ) / 2 + a ≤ ones x)).card : ℝ) ≤
      ∑ x : Fin L → Bool, Real.exp (s * (ones x - L / 2)) * Real.exp (-(s * a)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    calc ∑ x ∈ univ.filter (fun x : Fin L → Bool => (L : ℝ) / 2 + a ≤ ones x), (1 : ℝ)
        ≤ ∑ x ∈ univ.filter (fun x : Fin L → Bool => (L : ℝ) / 2 + a ≤ ones x),
            Real.exp (s * (ones x - L / 2)) * Real.exp (-(s * a)) := by
          apply Finset.sum_le_sum; intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          rw [← Real.exp_add]
          apply Real.one_le_exp
          nlinarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
  rw [← Finset.sum_mul, sum_exp_prod] at hind
  refine hind.trans ?_
  have hc : 2 * Real.cosh (s / 2) ≤ 2 * Real.exp ((s / 2) ^ 2 / 2) := by
    linarith [Real.cosh_le_exp_half_sq (s / 2)]
  calc (2 * Real.cosh (s / 2)) ^ L * Real.exp (-(s * a))
      ≤ (2 * Real.exp ((s / 2) ^ 2 / 2)) ^ L * Real.exp (-(s * a)) := by
        gcongr
    _ = 2 ^ L * Real.exp (L * ((s / 2) ^ 2 / 2) - s * a) := by
        rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; ring_nf
    _ = 2 ^ L * Real.exp (-2 * a ^ 2 / L) := by
        congr 2; rw [hs]; field_simp; ring

/-- **Central binomial bound.** -/
theorem centralBinom_sq_le (n : ℕ) : (Nat.centralBinom n : ℝ) ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : ((n + 1 : ℕ) : ℝ) * Nat.centralBinom (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hc : (Nat.centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1) * Nat.centralBinom n / (n + 1) := by
      rw [eq_div_iff hn1.ne']; push_cast at hrec; linarith
    rw [hc]
    push_cast
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), pow_succ]
    have key : (4 : ℝ) * (2 * n + 1) * (2 * n + 3) ≤ 16 * (n + 1) ^ 2 := by nlinarith
    have hC : (0 : ℝ) ≤ (Nat.centralBinom n : ℝ) ^ 2 := sq_nonneg _
    calc (2 * (2 * (n : ℝ) + 1) * Nat.centralBinom n) ^ 2 * (2 * ((n : ℝ) + 1) + 1)
        = ((Nat.centralBinom n : ℝ) ^ 2 * (2 * n + 1)) * (4 * (2 * n + 1) * (2 * n + 3)) := by ring
      _ ≤ (16 : ℝ) ^ n * (16 * ((n : ℝ) + 1) ^ 2) := by
          apply mul_le_mul ih key (by positivity) (by positivity)
      _ = (16 : ℝ) ^ n * 16 * ((n : ℝ) + 1) ^ 2 := by ring

/-! ## The biased step -/

/-- Sign with `sgn 0 = 0`. -/
noncomputable def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem sgn_mul_self (x : ℝ) : sgn x * x = |x| := by
  unfold sgn; split_ifs with h1 h2
  · rw [abs_of_pos h1]; ring
  · rw [abs_of_neg h2]; ring
  · have : x = 0 := by linarith [not_lt.mp h1, not_lt.mp h2]
    simp [this]

theorem sgn_neg (x : ℝ) : sgn (-x) = -sgn x := by
  unfold sgn; split_ifs <;> first | rfl | (exfalso; linarith)

variable {α : Type*} [AddCommGroup α] [Fintype α]

omit [Fintype α] in
/-- The density `1 − sgn g` averages to one over each pair `{v, v + a}`. -/
theorem bias_density (g : α → ℝ) (a : α) (hg : ∀ v, g (v + a) = -g v) (v : α) :
    (1 - sgn (g v)) + (1 - sgn (g (v + a))) = 2 := by
  rw [hg, sgn_neg]; ring

/-- An antiperiodic function has mean zero. -/
theorem sum_antiperiodic (g : α → ℝ) (a : α) (hg : ∀ v, g (v + a) = -g v) : ∑ v, g v = 0 := by
  have h : ∑ v, g (v + a) = ∑ v, g v := Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
  simp only [hg, Finset.sum_neg_distrib] at h
  linarith

/-- **The gain of the biased step**: under density `1 − sgn g`, the mean of `−g/2` is half the mean of `|g|`. -/
theorem bias_gain (g : α → ℝ) (a : α) (hg : ∀ v, g (v + a) = -g v) :
    ∑ v, (1 - sgn (g v)) * (-(g v) / 2) = (1 / 2) * ∑ v, |g v| := by
  have h0 := sum_antiperiodic g a hg
  have : ∀ v, (1 - sgn (g v)) * (-(g v) / 2) = -(g v) / 2 + |g v| / 2 := by
    intro v; rw [← sgn_mul_self]; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib, h0]
  ring

/-! ## A residue class of a unimodal sequence -/

theorem card_window_le_one (m c lo : ℕ) (S : Finset ℕ)
    (hS : ∀ k ∈ S, k % m = c ∧ lo ≤ k ∧ k < lo + m) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨h1, h2, h3⟩ := hS x hx
  obtain ⟨h4, h5, h6⟩ := hS y hy
  have hx' := Nat.div_add_mod x m
  have hy' := Nat.div_add_mod y m
  rcases Nat.lt_or_ge (x / m) (y / m) with h | h
  · have : m * (x / m) + m ≤ m * (y / m) := by nlinarith
    omega
  · rcases Nat.lt_or_ge (y / m) (x / m) with h' | h'
    · have : m * (y / m) + m ≤ m * (x / m) := by nlinarith
      omega
    · have : x / m = y / m := le_antisymm h' h
      rw [← hx', ← hy', this, h1, h4]

theorem eq_of_mod_eq_of_close {m a b : ℕ} (h : a % m = b % m) (h1 : a < b + m) (h2 : b < a + m) : a = b := by
  have := card_window_le_one m (a % m) (min a b) {a, b} (by
    intro k hk; simp at hk
    rcases hk with rfl | rfl
    · exact ⟨rfl, min_le_left _ _, by omega⟩
    · exact ⟨h.symm, min_le_right _ _, by omega⟩)
  exact Finset.card_le_one.mp this a (by simp) b (by simp)

/-- **A residue class of a unimodal sequence.**  If `a ≥ 0` increases up to `μ`, decreases after it and is at most
`M`, then the terms with index `≡ c (mod m)` sum to at most `(1/m) Σ a + 2M`.  With binomial probabilities this is
the draft's bound `Pr(D_r ≡ e (mod P)) ≤ O(P⁻¹ + (r+1)^(−1/2))`. -/
theorem residue_class_le (a : ℕ → ℝ) (n m c μ : ℕ) (hm : 0 < m) (hμ : μ ≤ n) (ha : ∀ k, 0 ≤ a k)
    (hup : ∀ i j, i ≤ j → j ≤ μ → a i ≤ a j) (hdown : ∀ i j, μ ≤ i → i ≤ j → a j ≤ a i)
    {M : ℝ} (hM : ∀ k, a k ≤ M) :
    ∑ k ∈ (Finset.range n).filter (fun k => k % m = c), a k ≤
      (1 / m) * ∑ k ∈ Finset.range n, a k + 2 * M := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set K := (Finset.range n).filter (fun k => k % m = c)
  set KL := K.filter (fun k => k + m ≤ μ)
  set KR := K.filter (fun k => μ + m ≤ k)
  set KM1 := K.filter (fun k => ¬ k + m ≤ μ ∧ ¬ μ + m ≤ k ∧ k ≤ μ)
  set KM2 := K.filter (fun k => ¬ k + m ≤ μ ∧ ¬ μ + m ≤ k ∧ ¬ k ≤ μ)
  have hsplit : ∑ k ∈ K, a k = ∑ k ∈ KL, a k + ∑ k ∈ KR, a k + ∑ k ∈ KM1, a k + ∑ k ∈ KM2, a k := by
    rw [← Finset.sum_filter_add_sum_filter_not K (fun k => k + m ≤ μ)]
    rw [← Finset.sum_filter_add_sum_filter_not (K.filter (fun k => ¬ k + m ≤ μ)) (fun k => μ + m ≤ k)]
    rw [← Finset.sum_filter_add_sum_filter_not ((K.filter (fun k => ¬ k + m ≤ μ)).filter
      (fun k => ¬ μ + m ≤ k)) (fun k => k ≤ μ)]
    simp only [Finset.filter_filter, KL, KR, KM1, KM2]
    have e : K.filter (fun k => ¬ k + m ≤ μ ∧ μ + m ≤ k) = K.filter (fun k => μ + m ≤ k) := by
      ext k; simp only [Finset.mem_filter]; constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
    rw [e]; simp only [and_assoc]; ring
  -- the left part
  have hinjL : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) (KL ×ˢ Finset.range m : Finset (ℕ × ℕ)) := by
    rintro ⟨k1, i1⟩ h1 ⟨k2, i2⟩ h2 he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, KL, K]
      at h1 h2
    simp only at he
    have hk : k1 = k2 := by
      have r1 := h1.1.1.2; have r2 := h2.1.1.2
      exact eq_of_mod_eq_of_close (r1.trans r2.symm) (by omega) (by omega)
    subst hk; simp; omega
  have hL : (m : ℝ) * ∑ k ∈ KL, a k ≤ ∑ k ∈ (Finset.range n).filter (· < μ), a k := by
    have h1 : (m : ℝ) * ∑ k ∈ KL, a k ≤ ∑ p ∈ KL ×ˢ Finset.range m, a (p.1 + p.2) := by
      rw [Finset.sum_product, Finset.mul_sum]
      apply Finset.sum_le_sum; intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      calc (m : ℝ) * a k = ∑ i ∈ Finset.range m, a k := by simp
        _ ≤ ∑ i ∈ Finset.range m, a (k + i) := Finset.sum_le_sum fun i hi => hup _ _ (by omega)
            (by have := Finset.mem_range.mp hi; omega)
    refine h1.trans ?_
    rw [← Finset.sum_image hinjL]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ha _)
    intro j hj
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range, KL, K] at hj
    obtain ⟨⟨k, i⟩, ⟨⟨⟨hk1, -⟩, hk2⟩, hi⟩, rfl⟩ := hj
    simp only [Finset.mem_filter, Finset.mem_range]; omega
  -- the right part
  have hinjR : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (KR ×ˢ Finset.range m : Finset (ℕ × ℕ)) := by
    rintro ⟨k1, i1⟩ h1 ⟨k2, i2⟩ h2 he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, KR, K]
      at h1 h2
    simp only at he
    have hk : k1 = k2 := by
      have r1 := h1.1.1.2; have r2 := h2.1.1.2
      exact eq_of_mod_eq_of_close (r1.trans r2.symm) (by omega) (by omega)
    subst hk; simp; omega
  have hR : (m : ℝ) * ∑ k ∈ KR, a k ≤ ∑ k ∈ (Finset.range n).filter (fun k => ¬ k < μ), a k := by
    have h1 : (m : ℝ) * ∑ k ∈ KR, a k ≤ ∑ p ∈ KR ×ˢ Finset.range m, a (p.1 - p.2) := by
      rw [Finset.sum_product, Finset.mul_sum]
      apply Finset.sum_le_sum; intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      calc (m : ℝ) * a k = ∑ i ∈ Finset.range m, a k := by simp
        _ ≤ ∑ i ∈ Finset.range m, a (k - i) := Finset.sum_le_sum fun i hi => hdown _ _
            (by have := Finset.mem_range.mp hi; omega) (by omega)
    refine h1.trans ?_
    rw [← Finset.sum_image hinjR]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ha _)
    intro j hj
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range, KR, K] at hj
    obtain ⟨⟨k, i⟩, ⟨⟨⟨hk1, -⟩, hk2⟩, hi⟩, rfl⟩ := hj
    simp only [Finset.mem_filter, Finset.mem_range]; omega
  -- the middle
  have hM0 : 0 ≤ M := le_trans (ha 0) (hM 0)
  have hmid : ∀ T : Finset ℕ, T.card ≤ 1 → ∑ k ∈ T, a k ≤ M := by
    intro T hT
    calc ∑ k ∈ T, a k ≤ T.card • M := Finset.sum_le_card_nsmul _ _ _ (fun k _ => hM k)
      _ ≤ 1 • M := by rw [nsmul_eq_mul, nsmul_eq_mul]; gcongr
      _ = M := one_smul _ _
  have h1 : KM1.card ≤ 1 := card_window_le_one m c (μ + 1 - m) KM1 (by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_range, KM1, K] at hk; omega)
  have h2 : KM2.card ≤ 1 := card_window_le_one m c (μ + 1) KM2 (by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_range, KM2, K] at hk; omega)
  have htot : ∑ k ∈ (Finset.range n).filter (· < μ), a k +
      ∑ k ∈ (Finset.range n).filter (fun k => ¬ k < μ), a k = ∑ k ∈ Finset.range n, a k :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [hsplit]
  have e1 : ∑ k ∈ KL, a k ≤ (1 / m) * ∑ k ∈ (Finset.range n).filter (· < μ), a k := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hmr]; linarith
  have e2 : ∑ k ∈ KR, a k ≤ (1 / m) * ∑ k ∈ (Finset.range n).filter (fun k => ¬ k < μ), a k := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hmr]; linarith
  have := hmid KM1 h1
  have := hmid KM2 h2
  rw [← htot, mul_add]
  linarith

/-! ## Binomial residue classes -/

theorem choose_up {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ n / 2) : Nat.choose n i ≤ Nat.choose n j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    exact (ih (by omega) (by omega)).trans
      (by rw [← Nat.add_assoc]; exact Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_down {n i j : ℕ} (hi : n / 2 ≤ i) (hij : i ≤ j) : Nat.choose n j ≤ Nat.choose n i := by
  rcases Nat.eq_or_lt_of_le hi with h | h
  · rw [← h]; exact Nat.choose_le_middle _ _
  rcases Nat.lt_or_ge n j with hj | hj
  · rw [Nat.choose_eq_zero_of_lt hj]; exact Nat.zero_le _
  rw [← Nat.choose_symm hj, ← Nat.choose_symm (hij.trans hj)]
  exact choose_up (by omega) (by omega)

/-- The middle binomial coefficient is at most `2^r/√(r+1)`. -/
theorem choose_middle_le (r : ℕ) : (Nat.choose r (r / 2) : ℝ) * Real.sqrt (r + 1) ≤ 2 ^ r := by
  have key : ∀ (C : ℝ) (x y : ℝ), 0 ≤ C → 0 ≤ x → 0 ≤ y → C ^ 2 * x ≤ y ^ 2 → C * Real.sqrt x ≤ y := by
    intro C x y hC hx hy h
    rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_sq hy]
    exact Real.sqrt_le_sqrt h
  apply key _ _ _ (by positivity) (by positivity) (by positivity)
  rcases Nat.even_or_odd r with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have h := centralBinom_sq_le n
    rw [show (n + n) / 2 = n by omega, show n + n = 2 * n by ring, ← Nat.centralBinom_eq_two_mul_choose]
    push_cast
    calc (Nat.centralBinom n : ℝ) ^ 2 * (2 * n + 1) ≤ 16 ^ n := h
      _ = (2 ^ (2 * n)) ^ 2 := by rw [← pow_mul, show 2 * n * 2 = 4 * n by ring, pow_mul]; norm_num
  · have h := centralBinom_sq_le (n + 1)
    have hc : (Nat.centralBinom (n + 1) : ℝ) = 2 * Nat.choose (2 * n + 1) n := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half]; push_cast; ring
    rw [show (2 * n + 1) / 2 = n by omega]
    rw [hc] at h; push_cast at h ⊢
    have : (Nat.choose (2 * n + 1) n : ℝ) ^ 2 * (2 * n + 1 + 1) ≤ (Nat.choose (2 * n + 1) n : ℝ) ^ 2 * (2 * (n + 1) + 1) := by
      gcongr; linarith
    calc (Nat.choose (2 * n + 1) n : ℝ) ^ 2 * (2 * n + 1 + 1)
        ≤ (Nat.choose (2 * n + 1) n : ℝ) ^ 2 * (2 * (n + 1) + 1) := this
      _ ≤ 16 ^ (n + 1) / 4 := by nlinarith
      _ = (2 ^ (2 * n + 1)) ^ 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul,
            show 4 * (n + 1) = (2 * n + 1) * 2 + 2 by ring, pow_add]; norm_num

/-- **The residue-class bound for a fair walk** (Lemma 1, "Reaching good differences"): among the `2^r` step
sequences, those whose number of up-steps is `≡ c (mod m)` number at most `2^r/m + 2·2^r/√(r+1)`. -/
theorem binomial_residue_le (r m c : ℕ) (hm : 0 < m) :
    ∑ k ∈ (Finset.range (r + 1)).filter (fun k => k % m = c), (Nat.choose r k : ℝ) ≤
      2 ^ r / m + 2 * (2 ^ r / Real.sqrt (r + 1)) := by
  have h := residue_class_le (fun k => (Nat.choose r k : ℝ)) (r + 1) m c (r / 2) hm (by omega)
    (fun k => by positivity)
    (fun i j hij hj => by exact_mod_cast choose_up hij hj)
    (fun i j hi hij => by exact_mod_cast choose_down hi hij)
    (M := (Nat.choose r (r / 2) : ℝ)) (fun k => by exact_mod_cast Nat.choose_le_middle k r)
  have hsum : ∑ k ∈ Finset.range (r + 1), (Nat.choose r k : ℝ) = 2 ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  rw [hsum] at h
  have hmid : (Nat.choose r (r / 2) : ℝ) ≤ 2 ^ r / Real.sqrt (r + 1) := by
    rw [le_div_iff₀ (by positivity)]; exact choose_middle_le r
  calc _ ≤ 1 / (m : ℝ) * 2 ^ r + 2 * (Nat.choose r (r / 2) : ℝ) := h
    _ ≤ 2 ^ r / m + 2 * (2 ^ r / Real.sqrt (r + 1)) := by
        rw [one_div_mul_eq_div]; linarith

end Collatz
