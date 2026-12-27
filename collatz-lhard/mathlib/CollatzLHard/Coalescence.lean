import CollatzLHard.Tail
import CollatzLHard.OrdSwap

/-!
# Appendix A: the coalescence estimates, proved

* `tail_log`: from the start `(p, z)`, **`Pr(τ ≥ n) ≤ C (1 + p + √log(2 + |z|))/√n`**.  As in the draft: first run
  `j = ⌈log(2 + |z|)/log(1/ρ)⌉` steps, after which `E U_j ≤ ρ^j U₀ + 1/(1 − ρ) = O(1)` (`ex_contract` with
  `E U' ≤ ρ U + 1`) and `E p_j ≤ p + √j` (from `E p'² ≤ p² + 1`), then apply `tail` to the remaining steps.
* `coalescenceU`: **the unequal-exponent estimate of Appendix A** (`CoalescenceU C`, the hypothesis of Step 4).
* `coalescence`: **estimate (1)** (`Coalescence C₀`, the hypothesis of Lemma 1).
* `ord_hard_unconditional`: the reduction of `OrdSwap.ord_hard` with both hypotheses discharged.
-/

namespace Collatz.Chain

open Finset

/-! ## The gap's second moment -/

theorem Pv_sq (q : ℕ × ℤ) : Pv (fun q => ((q.1 : ℝ)) ^ 2) q ≤ (q.1 : ℝ) ^ 2 + 1 := by
  obtain ⟨p, Z⟩ := q
  cases hz : zo Z
  · rw [Pv_even _ p Z hz]; simp
  · by_cases hp : p = 0
    · subst hp; rw [Pv_odd_zero _ Z hz]; simp
    · rw [Pv_odd_pos _ p Z hz hp]
      obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; push_cast; nlinarith

theorem ex_U (j : ℕ) (s : St) :
    Ex stepSt j (fun s => U s.q) s ≤ ρ ^ j * U s.q + 1 / (1 - ρ) := by
  have h := ex_contract (step := stepSt) (fun s => U s.q) ρ 1 ρ_pos.le
    (fun s => by have := Pv_U s.q; have e := avg_xbit s U; unfold Pv at this; unfold ρ; linarith) j s
  have hg : ∑ i ∈ range j, ρ ^ i ≤ 1 / (1 - ρ) := by
    have hρ := ρ_lt_one; have hρ0 := ρ_pos
    rw [geom_sum_eq hρ.ne]
    have e : (ρ ^ j - 1) / (ρ - 1) = (1 - ρ ^ j) / (1 - ρ) := by
      rw [← neg_sub, ← neg_sub 1 ρ, neg_div_neg_eq]
    rw [e]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have : 0 ≤ ρ ^ j := by positivity
    linarith
  linarith

theorem ex_p (j : ℕ) (s : St) : Ex stepSt j (fun s => (s.p : ℝ)) s ≤ s.p + Real.sqrt j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [Ex]
  have h2 := ex_contract (step := stepSt) (fun s => (s.p : ℝ) ^ 2) 1 1 zero_le_one
    (fun s => by
      have := Pv_sq s.q; have e := avg_xbit s (fun q => (q.1 : ℝ) ^ 2); unfold Pv at this
      simp only [St.q] at this e ⊢; linarith) j s
  simp only [one_pow, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at h2
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set t := Real.sqrt ((s.p : ℝ) ^ 2 + j) with htd
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have htt : t ^ 2 = (s.p : ℝ) ^ 2 + j := Real.sq_sqrt (by positivity)
  have hpt : ∀ s' : St, (s'.p : ℝ) ≤ 1 / (2 * t) * (s'.p : ℝ) ^ 2 + t / 2 := by
    intro s'
    rw [div_mul_eq_mul_div, one_mul, div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((s'.p : ℝ) - t)]
  have h1 := ex_mono (step := stepSt) hpt j s
  rw [ex_affine] at h1
  have h3 : 1 / (2 * t) * Ex stepSt j (fun s => (s.p : ℝ) ^ 2) s ≤ 1 / (2 * t) * ((s.p : ℝ) ^ 2 + j) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 1 / (2 * t) * ((s.p : ℝ) ^ 2 + j) + t / 2 = t := by
    rw [← htt]; field_simp; ring
  have h5 : t ≤ s.p + Real.sqrt j := by
    rw [htd, Real.sqrt_le_left]
    · have := Real.sq_sqrt (show (0 : ℝ) ≤ j by positivity)
      have := Real.sqrt_nonneg (j : ℝ)
      have : (0 : ℝ) ≤ s.p := Nat.cast_nonneg _
      nlinarith
    · positivity
  linarith

theorem ex_lin (f g : St → ℝ) (a b c : ℝ) : ∀ k s,
    Ex stepSt k (fun s => a * f s + b * g s + c) s = a * Ex stepSt k f s + b * Ex stepSt k g s + c := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; simp only [Ex, ih]; ring

/-- The constant of `tail`. -/
noncomputable def Cb : ℝ := 28802 + bw

/-- **Run `j` steps, then use `tail`.** -/
theorem tail_split (n j : ℕ) (hj : j < n) (s : St) :
    Ex stepSt n (alive (A := Abs)) s ≤
      43 * (ρ ^ j * U s.q + 1 / (1 - ρ) + 3 * (s.p + Real.sqrt j) + Cb) / Real.sqrt (n - j : ℕ) := by
  have hnj : 1 ≤ n - j := by omega
  have hr : 0 < Real.sqrt (n - j : ℕ) := Real.sqrt_pos.mpr (by exact_mod_cast hnj)
  set r := Real.sqrt (n - j : ℕ)
  have hpt : ∀ s' : St, Ex stepSt (n - j) (alive (A := Abs)) s' ≤
      (43 / r) * U s'.q + (129 / r) * (s'.p : ℝ) + 43 * Cb / r := by
    intro s'
    have := tail (n - j) hnj s'.q s'.o
    have e : (⟨s'.q.1, s'.q.2, s'.o⟩ : St) = s' := rfl
    rw [e] at this
    calc _ ≤ _ := this
      _ = (43 / r) * U s'.q + (129 / r) * (s'.p : ℝ) + 43 * Cb / r := by unfold Cb; simp only [St.q]; ring
  rw [show n = j + (n - j) by omega, ex_add_time]
  have h1 := ex_mono (step := stepSt) hpt j s
  rw [ex_lin] at h1
  have hU := ex_U j s
  have hp := ex_p j s
  have a1 : 43 / r * Ex stepSt j (fun s => U s.q) s ≤ 43 / r * (ρ ^ j * U s.q + 1 / (1 - ρ)) :=
    mul_le_mul_of_nonneg_left hU (by positivity)
  have a2 : 129 / r * Ex stepSt j (fun s => (s.p : ℝ)) s ≤ 129 / r * (s.p + Real.sqrt j) :=
    mul_le_mul_of_nonneg_left hp (by positivity)
  calc _ ≤ _ := h1
    _ ≤ 43 / r * (ρ ^ j * U s.q + 1 / (1 - ρ)) + 129 / r * (s.p + Real.sqrt j) + 43 * Cb / r := by linarith
    _ = _ := by ring

/-- `α = log(1/ρ) > 0`. -/
noncomputable def α : ℝ := Real.log (1 / ρ)

theorem α_pos : 0 < α := by
  unfold α; apply Real.log_pos; rw [lt_div_iff₀ ρ_pos]; linarith [ρ_lt_one]

/-- The constant of `tail_log`. -/
noncomputable def Ct : ℝ := 86 * (4 + 1 / (1 - ρ) + Cb + 3 / Real.sqrt α)

theorem Cb_pos : 0 < Cb := by unfold Cb; have := bw_pos; linarith

/-- **The coalescence tail with logarithmic dependence on the displacement.** -/
theorem tail_log (n p : ℕ) (z : ℤ) (hn : 1 ≤ n) :
    Ex stepSt n (alive (A := Abs)) ⟨p, z, false⟩ ≤
      Ct * (1 + p + Real.sqrt (Real.log (2 + |(z : ℝ)|))) / Real.sqrt n := by
  have hα := α_pos
  have hρ := ρ_lt_one; have hρ0 := ρ_pos
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  set Lz := Real.log (2 + |(z : ℝ)|) with hLz
  have hz2 : (2 : ℝ) ≤ 2 + |(z : ℝ)| := by have := abs_nonneg (z : ℝ); linarith
  have hL0 : 0 < Lz := Real.log_pos (by linarith)
  have hR : 0 < 1 / (1 - ρ) := by apply div_pos one_pos; linarith
  have hCb := Cb_pos
  set K := 4 + 1 / (1 - ρ) + Cb + 3 / Real.sqrt α with hK
  have hK3 : 3 / Real.sqrt α ≤ K := by
    have : 0 ≤ 1 / (1 - ρ) := hR.le; linarith
  have hKpos : 4 ≤ K := by
    have : 0 ≤ 3 / Real.sqrt α := by positivity
    rw [hK]; linarith
  have hsn : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  set j := ⌈Lz / α⌉₊ with hjd
  have hj1 : Lz / α ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < Lz / α + 1 := Nat.ceil_lt_add_one (by positivity)
  -- `√j ≤ √Lz / √α + 1`
  have hsj : Real.sqrt j ≤ Real.sqrt Lz / Real.sqrt α + 1 := by
    rw [Real.sqrt_le_left]
    · have e : (Real.sqrt Lz / Real.sqrt α) ^ 2 = Lz / α := by
        rw [div_pow, Real.sq_sqrt hL0.le, Real.sq_sqrt hα.le]
      have : 0 ≤ Real.sqrt Lz / Real.sqrt α := by positivity
      nlinarith
    · positivity
  have hsL := Real.sqrt_nonneg Lz
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  by_cases hcase : 2 * j ≤ n
  · have hjn : j < n := by omega
    have h := tail_split n j hjn ⟨p, z, false⟩
    simp only [St.q] at h
    -- `ρ^j U₀ ≤ 1`
    have hρj : ρ ^ j * U (p, z) ≤ 1 := by
      have hU : U (p, z) ≤ 2 + |(z : ℝ)| := by
        unfold U
        rw [Real.sqrt_le_left (by positivity)]
        have : |(z : ℝ)| / 3 ^ p ≤ |(z : ℝ)| := div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))
        nlinarith
      have hpow : ρ ^ j ≤ (2 + |(z : ℝ)|)⁻¹ := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_inv, ← hLz]
        have : Real.log ρ = -α := by unfold α; rw [one_div, Real.log_inv, neg_neg]
        rw [this]
        have := (div_le_iff₀ hα).mp hj1
        nlinarith
      calc ρ ^ j * U (p, z) ≤ (2 + |(z : ℝ)|)⁻¹ * (2 + |(z : ℝ)|) :=
            mul_le_mul hpow hU (U_nonneg _) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hnj : (n : ℝ) / 2 ≤ ((n - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjn.le]; have : (2 * j : ℝ) ≤ n := by exact_mod_cast hcase
      linarith
    have hsq : Real.sqrt n ≤ 2 * Real.sqrt (n - j : ℕ) := by
      have h1 : Real.sqrt (n / 2) ≤ Real.sqrt (n - j : ℕ) := Real.sqrt_le_sqrt hnj
      have h2 : Real.sqrt n = Real.sqrt 2 * Real.sqrt (n / 2) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
      have h3 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rw [h2]; nlinarith [Real.sqrt_nonneg (n / 2 : ℝ)]
    have hr : 0 < Real.sqrt (n - j : ℕ) := by linarith
    have hnum : 0 ≤ 43 * (ρ ^ j * U (p, z) + 1 / (1 - ρ) + 3 * (p + Real.sqrt j) + Cb) := by
      have := U_nonneg (p, z); have := Real.sqrt_nonneg (j : ℝ); positivity
    calc _ ≤ _ := h
      _ ≤ 43 * (ρ ^ j * U (p, z) + 1 / (1 - ρ) + 3 * (p + Real.sqrt j) + Cb) * 2 / Real.sqrt n := by
          rw [div_le_div_iff₀ hr (by linarith)]; nlinarith
      _ ≤ Ct * (1 + p + Real.sqrt Lz) / Real.sqrt n := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          unfold Ct; rw [← hK]
          have e3 : 3 * (Real.sqrt Lz / Real.sqrt α) = (3 / Real.sqrt α) * Real.sqrt Lz := by ring
          have : (3 / Real.sqrt α) * Real.sqrt Lz ≤ K * Real.sqrt Lz := mul_le_mul_of_nonneg_right hK3 hsL
          have h3p : 3 * (p : ℝ) ≤ K * p := mul_le_mul_of_nonneg_right (by linarith) hp0
          have eR : 86 * K * (1 + p + Real.sqrt Lz) = 86 * K + 86 * (K * p) + 86 * (K * Real.sqrt Lz) := by ring
          have eL : 43 * (ρ ^ j * U (p, z) + 1 / (1 - ρ) + 3 * (p + Real.sqrt j) + Cb) * 2 =
              86 * (ρ ^ j * U (p, z)) + 86 * (1 / (1 - ρ)) + 258 * p + 258 * Real.sqrt j + 86 * Cb := by ring
          rw [eR, eL]
          have hKd : 4 + 1 / (1 - ρ) + Cb ≤ K := by
            rw [hK]; have : 0 ≤ 3 / Real.sqrt α := by positivity
            linarith
          linarith
  · push Not at hcase
    have h1 := ex_alive_le_one (step := stepSt) (A := Abs) n ⟨p, z, false⟩
    refine h1.trans ?_
    rw [le_div_iff₀ (by linarith), one_mul]
    have hn2 : (n : ℝ) ≤ 2 * j := by exact_mod_cast hcase.le
    have : Real.sqrt n ≤ 2 * (Real.sqrt Lz / Real.sqrt α + 1) := by
      rw [Real.sqrt_le_left (by positivity)]
      have := Real.sq_sqrt (show (0 : ℝ) ≤ j by positivity)
      nlinarith [Real.sqrt_nonneg (j : ℝ)]
    unfold Ct; rw [← hK]
    have e3 : Real.sqrt Lz / Real.sqrt α = (1 / Real.sqrt α) * Real.sqrt Lz := by ring
    have h4 : 1 / Real.sqrt α ≤ K := by
      have : 1 / Real.sqrt α ≤ 3 / Real.sqrt α := div_le_div_of_nonneg_right (by norm_num) hsa.le
      linarith
    have : (1 / Real.sqrt α) * Real.sqrt Lz ≤ K * Real.sqrt Lz := mul_le_mul_of_nonneg_right h4 hsL
    nlinarith

/-! ## The two estimates -/

theorem Ct_pos : 344 ≤ Ct := by
  unfold Ct
  have := Cb_pos; have : 0 < 1 / (1 - ρ) := div_pos one_pos (by linarith [ρ_lt_one])
  have : 0 ≤ 3 / Real.sqrt α := by have := α_pos; positivity
  linarith

/-- **The unequal-exponent estimate of Appendix A**, proved. -/
theorem coalescenceU : Collatz.Adic.CoalescenceU Ct := by
  intro n p z hn
  classical
  have e : (univ.filter fun h : Fin (2 ^ n) => ¬ Collatz.Adic.MeetU n p z h) =
      univ.filter fun h : Fin (2 ^ n) => ¬ Abs (trk n ⟨p, z, false⟩ ((h : ℕ) : ℤ)) := by
    ext h; simp only [mem_filter, mem_univ, true_and]
    exact not_congr (meet_iff n p z ((h : ℕ) : ℤ))
  have hc := count_alive n p z
  have ht := tail_log n p z hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  calc ((univ.filter fun h : Fin (2 ^ n) => ¬ Collatz.Adic.MeetU n p z h).card : ℝ)
      = ((univ.filter fun h : Fin (2 ^ n) => ¬ Abs (trk n ⟨p, z, false⟩ ((h : ℕ) : ℤ))).card : ℝ) := by
        rw [e]
    _ = 2 ^ n * Ex stepSt n (alive (A := Abs)) ⟨p, z, false⟩ := by convert hc
    _ ≤ 2 ^ n * (Ct * (1 + p + Real.sqrt (Real.log (2 + |(z : ℝ)|))) / Real.sqrt n) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

theorem trk_shift (t : ℕ) (s : St) (x : ℤ) : trk t s (x + 2 ^ t) = trk t s x := by
  rw [← runF_pv, ← runF_pv]
  have := pv_shift t x 1
  rw [mul_one] at this; rw [this]

/-- Counting over `ZMod (2^(t+1))` at horizon `t` is twice counting over `Fin (2^t)`. -/
theorem count_double (t : ℕ) (F : ℕ → Prop) [DecidablePred F] (hF : ∀ x, F (x + 2 ^ t) ↔ F x) :
    (univ.filter fun x : ZMod (2 ^ (t + 1)) => F x.val).card = 2 * (univ.filter fun h : Fin (2 ^ t) => F h).card := by
  have hA : (univ.filter fun x : ZMod (2 ^ (t + 1)) => F x.val).card = ((range (2 ^ (t + 1))).filter F).card := by
    apply card_bij (fun x _ => x.val)
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
      simp only [mem_filter, mem_range]; exact ⟨ZMod.val_lt x, hx⟩
    · intro x _ y _ h; exact ZMod.val_injective _ h
    · intro b hb; simp only [mem_filter, mem_range] at hb
      refine ⟨(b : ZMod (2 ^ (t + 1))), ?_, ZMod.val_cast_of_lt hb.1⟩
      simp only [mem_filter, mem_univ, true_and]; rw [ZMod.val_cast_of_lt hb.1]; exact hb.2
  have hC : (univ.filter fun h : Fin (2 ^ t) => F h).card = ((range (2 ^ t)).filter F).card := by
    apply card_bij (fun x _ => x.val)
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
      simp only [mem_filter, mem_range]; exact ⟨x.isLt, hx⟩
    · intro x _ y _ h; exact Fin.ext h
    · intro b hb; simp only [mem_filter, mem_range] at hb
      exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩
  have hB : ((range (2 ^ (t + 1))).filter F).card = 2 * ((range (2 ^ t)).filter F).card := by
    rw [card_filter, card_filter, show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by ring, sum_range_add]
    have : ∀ x ∈ range (2 ^ t), (if F (2 ^ t + x) then 1 else 0) = (if F x then 1 else 0) := by
      intro x _; rw [add_comm]; simp only [hF]
    rw [sum_congr rfl this]; ring
  rw [hA, hB, hC]

/-- **Estimate (1)** of the draft, proved. -/
theorem coalescence : Collatz.Coalescence (2 * Ct) := by
  intro t c
  classical
  set F : ℕ → Prop := fun x => ¬ Abs (trk t ⟨0, c, false⟩ (x : ℤ))
  have hF : ∀ x, F (x + 2 ^ t) ↔ F x := by
    intro x; simp only [F]; push_cast; rw [trk_shift]
  have e1 : (univ.filter fun x : ZMod (2 ^ (t + 1)) => ¬ Meets t x.val c) =
      univ.filter fun x : ZMod (2 ^ (t + 1)) => F x.val := by
    ext x; simp only [mem_filter, mem_univ, true_and, F, Meets]
    rw [← meet_iff]; simp
  have hd := count_double t F hF
  have hc := count_alive t 0 c
  have hEx : ((univ.filter fun x : ZMod (2 ^ (t + 1)) => ¬ Meets t x.val c).card : ℝ) /
      ((2 ^ (t + 1) : ℕ) : ℝ) = Ex stepSt t (alive (A := Abs)) ⟨0, c, false⟩ := by
    rw [e1]
    have : ((univ.filter fun x : ZMod (2 ^ (t + 1)) => F x.val).card : ℝ) =
        2 * ((univ.filter fun h : Fin (2 ^ t) => F h).card : ℝ) := by exact_mod_cast hd
    rw [this]
    have hc' : ((univ.filter fun h : Fin (2 ^ t) => F h).card : ℝ) =
        2 ^ t * Ex stepSt t (alive (A := Abs)) ⟨0, c, false⟩ := by convert hc
    rw [hc']; push_cast; rw [pow_succ]; field_simp
  rw [hEx]
  have hCt := Ct_pos
  set Lc := Real.log (2 + c)
  have hL0 : 0 ≤ Lc := Real.log_nonneg (by have : (0 : ℝ) ≤ c := Nat.cast_nonneg c; linarith)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h1 := ex_alive_le_one (step := stepSt) (A := Abs) 0 ⟨0, c, false⟩
    have : 1 ≤ Real.sqrt ((1 + Lc) / ((0 : ℕ) + 1)) := by
      rw [Real.one_le_sqrt]; push_cast; linarith
    nlinarith
  · have h := tail_log t 0 c ht
    have hzc : |((c : ℤ) : ℝ)| = c := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg c)
    rw [hzc] at h
    refine h.trans ?_
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
    have hsL := Real.sqrt_nonneg Lc
    -- `(1 + √L) ≤ √2 √(1 + L)` and `1/√t ≤ √2/√(t+1)`
    have k1 : 1 + Real.sqrt Lc ≤ Real.sqrt 2 * Real.sqrt (1 + Lc) := by
      rw [← Real.sqrt_mul (by norm_num), Real.le_sqrt (by positivity) (by positivity)]
      have := Real.sq_sqrt hL0
      nlinarith [sq_nonneg (1 - Real.sqrt Lc)]
    have k2 : Real.sqrt ((t : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt t := by
      rw [← Real.sqrt_mul (by norm_num)]; apply Real.sqrt_le_sqrt; linarith
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have e : Real.sqrt ((1 + Lc) / ((t : ℕ) + 1 : ℝ)) = Real.sqrt (1 + Lc) / Real.sqrt ((t : ℝ) + 1) := by
      rw [Real.sqrt_div (by positivity)]
    push_cast at e ⊢
    rw [e, div_le_iff₀ hst]
    have hst1 : 0 < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hst1]
    simp only [add_zero]
    have hs1 := Real.sqrt_nonneg (1 + Lc)
    calc Ct * (1 + Real.sqrt Lc) * Real.sqrt ((t : ℝ) + 1)
        ≤ Ct * (Real.sqrt 2 * Real.sqrt (1 + Lc)) * (Real.sqrt 2 * Real.sqrt t) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left k1 (by linarith)) k2 hst1.le (by positivity)
      _ = 2 * Ct * Real.sqrt (1 + Lc) * Real.sqrt t := by
          rw [show Ct * (Real.sqrt 2 * Real.sqrt (1 + Lc)) * (Real.sqrt 2 * Real.sqrt t) =
            Ct * (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (1 + Lc) * Real.sqrt t by ring, hs2]; ring

end Collatz.Chain

namespace Collatz.Adic

open Collatz.Chain Collatz.Ord

/-- **Section 6 with Appendix A proved: ORD reduces to Collatz parity prediction, unconditionally.**  For every
`n`, one seed family `c₀ + Σ_t [b_t] δ_t` and one step count `T`, chosen from `n` alone, decide ORD on `n` vertices:
for every line `π` through `0, …, n − 1` and all `a`, `b` on it, the seed selected by the instance's control bits has
parity `[a precedes b]` after `T` steps (with any high-order part `H`).  No hypotheses remain. -/
theorem ord_hard_unconditional :
    ∃ K : ℕ, 17 ≤ K ∧ ∃ w0 : ℕ, ∀ w, w0 ≤ w → ∀ n, 1 ≤ n → 8 * n ≤ w →
      ∃ (T : ℕ) (c0 : Z2) (δs : List Z2), δs.length = (wordPos n).length ∧
        T ≤ (wordPos n).length * draftCost K w + 2 + Nat.log 2 ((4 * n + 1) * (w ^ 20 * Lw K w ^ 4) ^ 30) ∧
        ∀ (π : List ℕ), π.Nodup → π.length = n → (∀ v ∈ π, v < n) → ∀ a b, a ∈ π → b ∈ π → ∀ H : Z2,
          par (Tn T (3 ^ ((w ^ 20 * Lw K w ^ 4) ^ 30) * (c0 + selSum δs (ordBits n π a b) + 2 ^ (T + 1) * H))) =
            if precedes π a b then 1 else 0 :=
  ord_hard (2 * Ct) Ct (by linarith [Ct_pos]) coalescence (by linarith [Ct_pos]) coalescenceU

end Collatz.Adic
