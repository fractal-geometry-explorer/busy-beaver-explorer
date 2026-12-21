import CollatzLHard.Terras

/-!
# Lemma 1: the gain of the biased block, given the earlier bits

Fix records `B_i + 3^(A_i) V` (integers `B_i`), a direction `λ`, and `t + 1 ≤ M`.  Let `f_i(v) = ±1` be the sign of
the parity of record `i` at step `t`, `g = Σ λ_i f_i`, and weight each `V < 2^M` by `1 − sgn g(V mod 2^(t+1))`.
`cond_gain`: the weighted total of `Σ_i λ_i (u_i − M/2)` over all `V < 2^M` is `2^(M−t−1) · ½ Σ_{v<2^(t+1)} |g v|`.
All steps other than step `t` average out: the weight is constant on the later bits, and averages to one over the top
bit of the block (Terras' bijection then makes every other centred count average to zero).  This is the computation
"`E Σ λ_i (u_i − L/2) ≥ ½ · ½ · (4w^(3/2))⁻¹`" of the draft, conditional on the first `J` bits.
-/

namespace Collatz

open Finset

theorem sum_range_mul_split {β : Type*} [AddCommMonoid β] (F : ℕ → β) (a b : ℕ) :
    ∑ n ∈ range (a * b), F n = ∑ r ∈ range b, ∑ v ∈ range a, F (v + a * r) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1; refine sum_congr rfl fun v _ => ?_; congr 1; ring

theorem sum_ones (M : ℕ) : ∑ x : Fin M → Bool, ones x = M * 2 ^ M / 2 := by
  have hinv : ∑ x : Fin M → Bool, ones x = ∑ x : Fin M → Bool, ones (fun i => !x i) :=
    Fintype.sum_equiv ⟨fun x i => !x i, fun x i => !x i, fun x => by simp, fun x => by simp⟩ _ _
      (fun x => by simp)
  have hneg : ∀ x : Fin M → Bool, ones (fun i => !x i) = M - ones x := by
    intro x; simp only [ones]
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    simp only [show ∀ b : Bool, ((if (!b) = true then (1 : ℝ) else 0) + if b = true then 1 else 0) = 1 by
      intro b; cases b <;> simp]
    simp
  simp only [hneg, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul] at hinv
  push_cast at hinv
  linarith

/-- **Each centred odd count averages to zero** over `H < 2^M` (Terras). -/
theorem terras_mean (M a : ℕ) (b : ℤ) :
    ∑ n ∈ range (2 ^ M), ((un M (b + 3 ^ a * (n : ℤ)) : ℝ) - M / 2) = 0 := by
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Finset.sum_range]
  have h := pv_affine_bij M a b
  rw [show ∑ i : Fin (2 ^ M), (un M (b + 3 ^ a * ((i : ℕ) : ℤ)) : ℝ) = ∑ x : Fin M → Bool, ones x by
    rw [← Fintype.sum_bijective _ h (fun i => (un M (b + 3 ^ a * ((i : ℕ) : ℤ)) : ℝ)) ones
      (fun i => un_eq_ones M _)]]
  rw [sum_ones]; push_cast; ring

/-- `un` splits over consecutive runs. -/
theorem un_add (k : ℕ) : ∀ (m : ℕ) (x : ℤ), un (m + k) x = un m x + un k (Tn m x) := by
  intro m
  induction m with
  | zero => intro x; simp [un, Tn]
  | succ m ih =>
    intro x
    rw [show m + 1 + k = (m + k) + 1 by ring]
    simp only [un, Tn]
    rw [ih (T x)]; ring

theorem Tn_add' (k : ℕ) : ∀ (m : ℕ) (x : ℤ), Tn (m + k) x = Tn k (Tn m x) := by
  intro m
  induction m with
  | zero => intro x; simp [Tn]
  | succ m ih =>
    intro x
    rw [show m + 1 + k = (m + k) + 1 by ring]
    simp only [Tn]; exact ih (T x)

theorem par_add_odd (z o : ℤ) (ho : o % 2 = 1) : par (z + o) = 1 - par z := by
  unfold par; split_ifs <;> omega

theorem three_pow_mod_two (n : ℕ) : (3 : ℤ) ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Int.mul_emod, ih]; rfl

/-! ## The setting -/

variable {m : ℕ} (B : Fin m → ℤ) (A : Fin m → ℕ) (l : Fin m → ℝ) (t : ℕ)

/-- The sign of the parity of record `i` at step `t`. -/
noncomputable def fsg (i : Fin m) (v : ℤ) : ℝ := if par (Tn t (B i + 3 ^ A i * v)) = 0 then 1 else -1

/-- `g = Σ λ_i f_i`. -/
noncomputable def gfun (v : ℤ) : ℝ := ∑ i, l i * fsg B A t i v

/-- The weight. -/
noncomputable def wt (v : ℤ) : ℝ := 1 - sgn (gfun B A l t v)

theorem fsg_anti (i : Fin m) (v : ℤ) : fsg B A t i (v + 2 ^ t) = -fsg B A t i v := by
  unfold fsg
  rw [show B i + 3 ^ A i * (v + 2 ^ t) = (B i + 3 ^ A i * v) + 2 ^ t * 3 ^ A i by ring, Tn_shift,
    par_add_odd _ _ (by rw [← pow_add]; exact three_pow_mod_two _)]
  have := par_le (Tn t (B i + 3 ^ A i * v))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> simp [h]

theorem gfun_anti (v : ℤ) : gfun B A l t (v + 2 ^ t) = -gfun B A l t v := by
  simp only [gfun, fsg_anti, mul_neg, sum_neg_distrib]

theorem wt_pair (v : ℤ) : wt B A l t v + wt B A l t (v + 2 ^ t) = 2 := by
  simp only [wt, gfun_anti, sgn_neg]; ring

/-- The centred parity at step `t` is `−f/2`. -/
theorem par_centred (i : Fin m) (v : ℤ) :
    (par (Tn t (B i + 3 ^ A i * v)) : ℝ) - 1 / 2 = -(fsg B A t i v) / 2 := by
  unfold fsg
  have := par_le (Tn t (B i + 3 ^ A i * v))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> simp [h] <;> norm_num

/-- The quantity Lemma 1 pushes: `Σ_i λ_i (u_i − M/2)` over `M` steps. -/
noncomputable def gain (M : ℕ) (V : ℤ) : ℝ := ∑ i, l i * ((un M (B i + 3 ^ A i * V) : ℝ) - M / 2)

/-- The odd count over `M = (t+1) + k` steps splits at step `t + 1`, the later part being a record in the higher
bits `r`. -/
theorem un_split (k : ℕ) (b : ℤ) (a : ℕ) (v r : ℤ) :
    un (t + 1 + k) (b + 3 ^ a * (v + 2 ^ (t + 1) * r)) =
      un (t + 1) (b + 3 ^ a * v) +
        un k (Tn (t + 1) (b + 3 ^ a * v) + 3 ^ (un (t + 1) (b + 3 ^ a * v) + a) * r) := by
  have e : b + 3 ^ a * (v + 2 ^ (t + 1) * r) = (b + 3 ^ a * v) + 2 ^ (t + 1) * (3 ^ a * r) := by ring
  rw [un_add, e, un_shift, Tn_shift, pow_add, mul_assoc]

/-- `u_(t+1) = u_t + parity at step t`. -/
theorem un_succ_split (x : ℤ) : un (t + 1) x = un t x + par (Tn t x) := by
  rw [un_add 1 t x]; simp [un]

theorem sum_pair (F : ℕ → ℝ) : ∑ v ∈ range (2 ^ (t + 1)), F v = ∑ v ∈ range (2 ^ t), (F v + F (v + 2 ^ t)) := by
  rw [show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by ring, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_; rw [add_comm (2 ^ t) v]

/-- **The conditional gain of the biased block.** -/
theorem cond_gain (k : ℕ) :
    ∑ r ∈ range (2 ^ k), ∑ v ∈ range (2 ^ (t + 1)),
      wt B A l t v * gain B A l (t + 1 + k) ((v : ℤ) + 2 ^ (t + 1) * r) =
    2 ^ k * ((1 / 2) * ∑ v ∈ range (2 ^ (t + 1)), |gfun B A l t v|) := by
  -- the later steps average out
  have hlate : ∀ v : ℕ, ∑ r ∈ range (2 ^ k), gain B A l (t + 1 + k) ((v : ℤ) + 2 ^ (t + 1) * r) =
      2 ^ k * ∑ i, l i * ((un (t + 1) (B i + 3 ^ A i * (v : ℤ)) : ℝ) - (t + 1) / 2) := by
    intro v
    simp only [gain, un_split]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hz := terras_mean k (un (t + 1) (B i + 3 ^ A i * (v : ℤ)) + A i) (Tn (t + 1) (B i + 3 ^ A i * (v : ℤ)))
    rw [← mul_sum]
    have : ∑ r ∈ range (2 ^ k), (((un (t + 1) (B i + 3 ^ A i * (v : ℤ)) +
        un k (Tn (t + 1) (B i + 3 ^ A i * ↑v) + 3 ^ (un (t + 1) (B i + 3 ^ A i * ↑v) + A i) * ((r : ℕ) : ℤ)) : ℕ) : ℝ)
        - ((t + 1 + k : ℕ) : ℝ) / 2) =
        ∑ r ∈ range (2 ^ k), (((un (t + 1) (B i + 3 ^ A i * (v : ℤ)) : ℝ) - (t + 1) / 2) +
          ((un k (Tn (t + 1) (B i + 3 ^ A i * ↑v) + 3 ^ (un (t + 1) (B i + 3 ^ A i * ↑v) + A i) * ((r : ℕ) : ℤ)) : ℝ)
            - k / 2)) := by
      refine sum_congr rfl fun r _ => ?_; push_cast; ring
    rw [this, sum_add_distrib, hz, add_zero, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  rw [sum_comm]
  simp only [← mul_sum, hlate]
  simp only [un_succ_split]
  -- split into the early steps and step t
  have hsplit : ∀ v : ℕ, ∑ i, l i * (((un t (B i + 3 ^ A i * (v : ℤ)) + par (Tn t (B i + 3 ^ A i * (v : ℤ))) : ℕ) : ℝ)
      - (t + 1) / 2) =
      ∑ i, l i * ((un t (B i + 3 ^ A i * (v : ℤ)) : ℝ) - t / 2) + (-(gfun B A l t v) / 2) := by
    intro v
    simp only [gfun, sum_div, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := par_centred B A t i (v : ℤ)
    push_cast
    linear_combination l i * this
  simp only [hsplit, mul_add, sum_add_distrib]
  -- early steps: zero
  have hearly : ∑ v ∈ range (2 ^ (t + 1)), wt B A l t v * (2 ^ k * ∑ i, l i * ((un t (B i + 3 ^ A i * (v : ℤ)) : ℝ) - t / 2))
      = 0 := by
    rw [sum_pair]
    have hsh : ∀ (i : Fin m) (v : ℕ), un t (B i + 3 ^ A i * (((v + 2 ^ t : ℕ)) : ℤ)) = un t (B i + 3 ^ A i * (v : ℤ)) := by
      intro i v
      rw [show B i + 3 ^ A i * (((v + 2 ^ t : ℕ)) : ℤ) = (B i + 3 ^ A i * (v : ℤ)) + 2 ^ t * 3 ^ A i by push_cast; ring,
        un_shift]
    simp only [hsh]
    have hw : ∀ v : ℕ, wt B A l t (((v + 2 ^ t : ℕ)) : ℤ) = 2 - wt B A l t v := by
      intro v; have := wt_pair B A l t v; push_cast; linarith
    simp only [hw]
    have : ∀ v : ℕ, wt B A l t v * (2 ^ k * ∑ i, l i * ((un t (B i + 3 ^ A i * (v : ℤ)) : ℝ) - t / 2)) +
        (2 - wt B A l t v) * (2 ^ k * ∑ i, l i * ((un t (B i + 3 ^ A i * (v : ℤ)) : ℝ) - t / 2)) =
        2 * 2 ^ k * ∑ i, l i * ((un t (B i + 3 ^ A i * (v : ℤ)) : ℝ) - t / 2) := by intro v; ring
    simp only [this, ← mul_sum]
    rw [sum_comm]
    simp only [← mul_sum, terras_mean, mul_zero, sum_const_zero]
  -- step t
  have hstep : ∑ v ∈ range (2 ^ (t + 1)), wt B A l t v * (2 ^ k * (-(gfun B A l t v) / 2)) =
      2 ^ k * ((1 / 2) * ∑ v ∈ range (2 ^ (t + 1)), |gfun B A l t v|) := by
    rw [sum_pair, sum_pair t (fun v : ℕ => |gfun B A l t v|)]
    have hg : ∀ v : ℕ, gfun B A l t (((v + 2 ^ t : ℕ)) : ℤ) = -gfun B A l t v := by
      intro v; push_cast; exact gfun_anti B A l t v
    simp only [wt, hg, sgn_neg, abs_neg, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have := sgn_mul_self (gfun B A l t v)
    linear_combination (2 ^ k : ℝ) * this
  rw [hearly, zero_add, hstep]

end Collatz
