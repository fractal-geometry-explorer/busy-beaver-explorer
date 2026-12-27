import CollatzLHard.TwoAdic

/-!
# Records in one history: the integer relation (5), the seven-step switch, and the spectator offsets (8)

* `affine_form`: (2) on `ℤ_[2]`: `2^k T^k(x) = 3^(u_k(x)) x + G` with `G` a nonnegative integer.
* `int_of_two_pow_mul`: a 2-adic integer `z` with `2^t z ∈ ℤ` is an integer (dyadic and 2-adically integral).
* `relation5`: **the integer relation (5)**.  Start from records `3^α H₀`, `3^β H₀` and run any `t` steps.  If the
  final exponents differ by `d`, then `Y = 3^d X + c` with `c` an ordinary integer.
* `switch`: **Step 2 of Proposition 1**.  For records `b + 3^a H`, `b + 1 + 3^a H` there is a residue
  `r₀ < 128` such that the seven-step substitution with `s = 3` and residue `r₀` gives
  `17 + 27q + 3^a H'`, `16 + 27q + 3^a H'`, and the residue `r₁ = r₀ + 3^(−a)` gives the same two forms
  interchanged.  The exponents do not move.
* `spectator_offset`: (8).  A spectator `b_i + 3^(a_i) H` starts the two settings from values differing by
  `3^(a_i − a)`.
-/

namespace Collatz.Adic

theorem affine_form (k : ℕ) : ∀ x : Z2, ∃ G : ℤ, 2 ^ k * Tn k x = 3 ^ un k x * x + G ∧ 0 ≤ G := by
  induction k with
  | zero => intro x; exact ⟨0, by simp [Tn, un], le_rfl⟩
  | succ k ih =>
    intro x
    obtain ⟨G, hG, h0⟩ := ih (T x)
    refine ⟨3 ^ un k (T x) * (par x : ℤ) + 2 * G, ?_, by positivity⟩
    simp only [Tn, un]
    have h2T := two_T x
    calc (2 : Z2) ^ (k + 1) * Tn k (T x) = 2 * (2 ^ k * Tn k (T x)) := by ring
      _ = 2 * (3 ^ un k (T x) * T x + G) := by rw [hG]
      _ = 3 ^ un k (T x) * (2 * T x) + 2 * G := by ring
      _ = _ := by rw [h2T]; push_cast; ring

/-- Dyadic and 2-adically integral means integer. -/
theorem int_of_two_pow_mul (t : ℕ) (z : Z2) (g : ℤ) (h : 2 ^ t * z = g) : ∃ c : ℤ, z = c ∧ 2 ^ t * c = g := by
  have hd : (2 ^ t : ℤ) ∣ g := by
    have := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := g) (n := t)).mp ?_
    · simpa using this
    push_cast
    rw [← h, norm_mul, norm_pow]
    have h2 : ‖(2 : Z2)‖ = 2⁻¹ := by
      have := PadicInt.norm_p (p := 2)
      simpa using this
    rw [h2, zpow_neg, zpow_natCast, inv_pow]
    have : ‖z‖ ≤ 1 := PadicInt.norm_le_one z
    have hp : (0 : ℝ) < (2 ^ t)⁻¹ := by positivity
    simpa using mul_le_of_le_one_right hp.le this
  obtain ⟨c, rfl⟩ := hd
  refine ⟨c, ?_, rfl⟩
  have h2 : (2 : Z2) ^ t ≠ 0 := pow_ne_zero _ two_ne_zero
  apply mul_left_cancel₀ h2
  rw [h]; push_cast; ring

/-- **The integer relation (5).**  Two records `3^α H₀`, `3^β H₀` after `t` steps, whose exponents then differ by
`d` (coefficients of `H₀`: `3^(α + u_Y) = 3^d · 3^(β + u_X)`), satisfy `Y = 3^d X + c` with `c ∈ ℤ`. -/
theorem relation5 (t : ℕ) (H0 : Z2) (α β d : ℕ)
    (he : α + un t (3 ^ α * H0) = d + β + un t (3 ^ β * H0)) :
    ∃ c : ℤ, Tn t (3 ^ α * H0) = 3 ^ d * Tn t (3 ^ β * H0) + c := by
  obtain ⟨GY, hY, -⟩ := affine_form t (3 ^ α * H0)
  obtain ⟨GX, hX, -⟩ := affine_form t (3 ^ β * H0)
  have e : (3 : Z2) ^ un t (3 ^ α * H0) * (3 ^ α * H0) = 3 ^ d * (3 ^ un t (3 ^ β * H0) * (3 ^ β * H0)) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add]
    congr 2; omega
  have key : 2 ^ t * (Tn t (3 ^ α * H0) - 3 ^ d * Tn t (3 ^ β * H0)) = ((GY - 3 ^ d * GX : ℤ) : Z2) := by
    push_cast
    linear_combination hY - 3 ^ d * hX + e
  obtain ⟨c, hc, -⟩ := int_of_two_pow_mul t _ _ key
  exact ⟨c, by linear_combination hc⟩

/-! ## The switch -/

theorem T7 (n m : ℤ) (u : ℕ) (hT : Collatz.Tn 7 n = m) (hu : Collatz.un 7 n = u) (q : Z2) :
    Tn 7 ((n : Z2) + 128 * q) = m + 3 ^ u * q ∧ un 7 ((n : Z2) + 128 * q) = u := by
  have e : (128 : Z2) = 2 ^ 7 := by norm_num
  rw [e, Tn_shift, un_shift, (Tn_cast 7 n).1, (Tn_cast 7 n).2, hT, hu]
  exact ⟨rfl, rfl⟩

theorem p3_mul_neg (a : ℤ) : p3 a * p3 (-a) = 1 := by
  rw [← p3_add, add_neg_cancel]; simp [p3]

/-- **The seven-step switch** (Step 2).  The two settings `r₀`, `r₁ = r₀ + 3^(−a)` realize the two bijections on the
active pair, with literally the same pair of output forms, and leave the exponent `a` unchanged. -/
theorem switch (b : Z2) (a : ℤ) : ∃ r0 : ℕ, r0 < 128 ∧ ∃ q : Z2, b + p3 a * r0 = 74 + 128 * q ∧
    ∀ H' : Z2,
      (Tn 7 (b + p3 a * ((r0 : Z2) + 2 ^ 7 * p3 (-3) * H')) = 17 + 27 * q + p3 a * H' ∧
       Tn 7 (b + 1 + p3 a * ((r0 : Z2) + 2 ^ 7 * p3 (-3) * H')) = 16 + 27 * q + p3 a * H') ∧
      (Tn 7 (b + p3 a * (((r0 : Z2) + p3 (-a)) + 2 ^ 7 * p3 (-3) * H')) = 16 + 27 * q + p3 a * H' ∧
       Tn 7 (b + 1 + p3 a * (((r0 : Z2) + p3 (-a)) + 2 ^ 7 * p3 (-3) * H')) = 17 + 27 * q + p3 a * H') := by
  -- the residue: `r₀ ≡ 3^(−a) (74 − b) (mod 128)`
  obtain ⟨n, k, hk⟩ := exists_int_rep 7 (p3 (-a) * (74 - b))
  refine ⟨n % 128, Nat.mod_lt _ (by norm_num), -(p3 a * (k + (n / 128 : ℕ))), ?_, ?_⟩
  · have hn : (n : Z2) = (n % 128 : ℕ) + 128 * (n / 128 : ℕ) := by
      have := Nat.mod_add_div n 128; exact_mod_cast this.symm
    have h1 := p3_mul_neg a
    linear_combination (-(p3 a)) * hk - p3 a * hn + (74 - b) * h1
  · intro H'
    set q := -(p3 a * (k + (n / 128 : ℕ))) with hq
    set r0 : Z2 := ((n % 128 : ℕ) : Z2)
    have base : b + p3 a * r0 = 74 + 128 * q := by
      have hn : (n : Z2) = (n % 128 : ℕ) + 128 * (n / 128 : ℕ) := by
        have := Nat.mod_add_div n 128; exact_mod_cast this.symm
      have h1 := p3_mul_neg a
      linear_combination (-(p3 a)) * hk - p3 a * hn + (74 - b) * h1
    have h1 := p3_mul_neg a
    have v74 := T7 74 17 3 (by decide) (by decide) q
    have v75 := T7 75 16 3 (by decide) (by decide) q
    have v76 := T7 76 17 3 (by decide) (by decide) q
    push_cast at v74 v75 v76
    have e0 : b + p3 a * r0 = 74 + 128 * q := base
    have e1 : b + 1 + p3 a * r0 = 75 + 128 * q := by linear_combination base
    have e2 : b + p3 a * (r0 + p3 (-a)) = 75 + 128 * q := by linear_combination base + h1
    have e3 : b + 1 + p3 a * (r0 + p3 (-a)) = 76 + 128 * q := by linear_combination base + h1
    have hs : ∀ (c : Z2) (r : Z2) (m : Z2), c + p3 a * r = m → un 7 m = 3 →
        Tn 7 (c + p3 a * (r + 2 ^ 7 * p3 (-3) * H')) = Tn 7 m + p3 a * H' := by
      intro c r m hm hu
      have := (chunk 7 c r a 3 H').1
      rw [hm, hu] at this
      rw [this]; congr 2; push_cast; ring_nf
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hs b r0 _ e0 v74.2, v74.1]; ring
    · rw [hs (b + 1) r0 _ e1 v75.2, v75.1]; ring
    · rw [hs b (r0 + p3 (-a)) _ e2 v75.2, v75.1]; ring
    · rw [hs (b + 1) (r0 + p3 (-a)) _ e3 v76.2, v76.1]; ring

/-- (8): a spectator's two starting values at the switch differ by `3^(a_i − a)`. -/
theorem spectator_offset (bi : Z2) (ai a : ℤ) (r0 X : Z2) :
    (bi + p3 ai * ((r0 + p3 (-a)) + X)) - (bi + p3 ai * (r0 + X)) = p3 (ai - a) := by
  rw [show ai - a = ai + -a by ring, p3_add]; ring

end Collatz.Adic
