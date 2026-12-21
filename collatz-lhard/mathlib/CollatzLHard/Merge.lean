import CollatzLHard.Step3
import CollatzLHard.Terras
import CollatzLHard.Assembly

/-!
# Tools for Step 4: residues, odd-count tails and merging of 2-adic records

* `rep n y`: the residue of `y ∈ ℤ_[2]` in `[0, 2^n)`; `amap`: `r ↦ rep n (b + 3^a r)` is a bijection of
  `Fin (2^n)` (multiplication by a unit, then translation).
* `count_hi`, `count_lo`: Hoeffding for the odd count of any 2-adic record over `n` steps, as counts of residues.
* `MeetU n p z h`: the integer trajectories from `h` and `3^p h + z` meet with balanced odd counts by time `n`
  (the event of Appendix A); `CoalescenceU C`: the unequal-exponent estimate of Appendix A, as a hypothesis.
* `merge_of_meet`, `count_nomerge`: if they meet, the records `X` and `Y = 3^p X + z` give **the same** record after
  an `n`-chunk; so the residues where they do not merge are at most the non-meeting `h`.
* `chunk_split`: a `(n₁ + n₂)`-chunk with residue `r₁ + 2^(n₁) r₂` is an `n₁`-chunk followed by an `n₂`-chunk.
* `copies`: **the integer displacement of Step 4.**  Two records started at `v` and `v + 3^e` (same exponent) and
  run through a common program are related by `Y = 3^p X + z` with `z ∈ ℤ`, once `3^(u_Y + e)` is an integer.
-/

namespace Collatz.Adic

open Finset Classical

theorem int_dvd_of_Z2_dvd (n : ℕ) (k : ℤ) (h : (2 : Z2) ^ n ∣ (k : Z2)) : (2 ^ n : ℤ) ∣ k := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨c, _, hc⟩ := int_of_two_pow_mul n y k hy.symm
  exact ⟨c, hc.symm⟩

theorem eq_of_dvd_of_lt {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : (2 ^ n : ℤ) ∣ (a : ℤ) - b) : a = b := by
  obtain ⟨c, hc⟩ := h
  have hp : (0 : ℤ) < 2 ^ n := by positivity
  have ha' : (a : ℤ) < 2 ^ n := by exact_mod_cast ha
  have hb' : (b : ℤ) < 2 ^ n := by exact_mod_cast hb
  have : c = 0 := by
    by_contra hc0
    rcases lt_or_gt_of_ne hc0 with h1 | h1
    · have : c ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ c := by omega
      nlinarith
  subst this; omega

noncomputable def rep (n : ℕ) (y : Z2) : ℕ := (Classical.choose (exists_int_rep n y)) % 2 ^ n

theorem rep_lt (n : ℕ) (y : Z2) : rep n y < 2 ^ n := Nat.mod_lt _ (by positivity)

theorem rep_spec (n : ℕ) (y : Z2) : (2 : Z2) ^ n ∣ y - (rep n y : Z2) := by
  have h := Classical.choose_spec (exists_int_rep n y)
  set k := Classical.choose (exists_int_rep n y)
  obtain ⟨q, hq⟩ := h
  refine ⟨q + (k / 2 ^ n : ℕ), ?_⟩
  have e : (k : Z2) = (k % 2 ^ n : ℕ) + 2 ^ n * (k / 2 ^ n : ℕ) := by
    have := Nat.mod_add_div k (2 ^ n); exact_mod_cast this.symm
  simp only [rep]
  linear_combination hq + e

theorem rep_eq_of {n k : ℕ} {y : Z2} (hk : k < 2 ^ n) (h : (2 : Z2) ^ n ∣ y - k) : rep n y = k := by
  apply eq_of_dvd_of_lt (rep_lt n y) hk
  apply int_dvd_of_Z2_dvd
  have := dvd_sub h (rep_spec n y)
  push_cast
  rw [show (rep n y : Z2) - k = (y - k) - (y - rep n y) by ring]; exact this

/-- `r ↦ rep n (b + 3^a r)` on `Fin (2^n)`. -/
noncomputable def amap (n : ℕ) (b : Z2) (a : ℤ) (r : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨rep n (b + p3 a * (r : ℕ)), rep_lt n _⟩

theorem amap_bij (n : ℕ) (b : Z2) (a : ℤ) : Function.Bijective (amap n b a) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun r r' h => ?_, rfl⟩
  have h' : rep n (b + p3 a * (r : ℕ)) = rep n (b + p3 a * (r' : ℕ)) := congrArg Fin.val h
  have d := dvd_sub (rep_spec n (b + p3 a * (r : ℕ))) (rep_spec n (b + p3 a * (r' : ℕ)))
  rw [h'] at d
  have d2 : (2 : Z2) ^ n ∣ (((r : ℕ) : ℤ) - ((r' : ℕ) : ℤ) : ℤ) := by
    have := dvd_mul_of_dvd_right d (p3 (-a))
    push_cast
    convert this using 1
    rw [show p3 (-a) * (b + p3 a * (r : ℕ) - (rep n (b + p3 a * (r' : ℕ)) : Z2) -
      (b + p3 a * (r' : ℕ) - (rep n (b + p3 a * (r' : ℕ)) : Z2))) = (p3 a * p3 (-a)) * ((r : ℕ) - (r' : ℕ)) by ring,
      p3_mul_neg, one_mul]
  exact Fin.ext (eq_of_dvd_of_lt r.isLt r'.isLt (int_dvd_of_Z2_dvd n _ d2))

theorem un_rep (n : ℕ) (y : Z2) : un n y = Collatz.un n (rep n y) :=
  un_eq_int n y (rep n y) (by push_cast; exact rep_spec n y)

/-- Hoeffding, upper tail, for any 2-adic record. -/
theorem count_hi (n : ℕ) (b : Z2) (a : ℤ) (hn : 0 < n) (c : ℝ) (hc : 0 ≤ c) :
    ((univ.filter (fun r : Fin (2 ^ n) => (n : ℝ) / 2 + c ≤ un n (b + p3 a * (r : ℕ)))).card : ℝ) ≤
      2 ^ n * Real.exp (-2 * c ^ 2 / n) := by
  have e : (univ.filter (fun r : Fin (2 ^ n) => (n : ℝ) / 2 + c ≤ un n (b + p3 a * (r : ℕ)))).card =
      (univ.filter (fun h : Fin (2 ^ n) => (n : ℝ) / 2 + c ≤ Collatz.un n ((0 : ℤ) + 3 ^ 0 * ((h : ℕ) : ℤ)))).card := by
    apply Finset.card_bij (fun r _ => amap n b a r)
    · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢
      simp only [amap, pow_zero, one_mul, zero_add]; rw [← un_rep]; exact hr
    · intro r _ r' _ h; exact (amap_bij n b a).1 h
    · intro h hh
      obtain ⟨r, hr⟩ := (amap_bij n b a).2 h
      refine ⟨r, ?_, hr⟩
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      rw [un_rep]; rw [← hr] at hh; simpa [amap] using hh
  rw [e]; exact odd_count_tail n 0 0 hn c hc

/-- Hoeffding, lower tail, for any 2-adic record. -/
theorem count_lo (n : ℕ) (b : Z2) (a : ℤ) (hn : 0 < n) (c : ℝ) (hc : 0 ≤ c) :
    ((univ.filter (fun r : Fin (2 ^ n) => (un n (b + p3 a * (r : ℕ)) : ℝ) ≤ n / 2 - c)).card : ℝ) ≤
      2 ^ n * Real.exp (-2 * c ^ 2 / n) := by
  have e : (univ.filter (fun r : Fin (2 ^ n) => (un n (b + p3 a * (r : ℕ)) : ℝ) ≤ n / 2 - c)).card =
      (univ.filter (fun h : Fin (2 ^ n) => (Collatz.un n ((0 : ℤ) + 3 ^ 0 * ((h : ℕ) : ℤ)) : ℝ) ≤ n / 2 - c)).card := by
    apply Finset.card_bij (fun r _ => amap n b a r)
    · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢
      simp only [amap, pow_zero, one_mul, zero_add]; rw [← un_rep]; exact hr
    · intro r _ r' _ h; exact (amap_bij n b a).1 h
    · intro h hh
      obtain ⟨r, hr⟩ := (amap_bij n b a).2 h
      refine ⟨r, ?_, hr⟩
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      rw [un_rep]; rw [← hr] at hh; simpa [amap] using hh
  rw [e]; exact odd_count_low n 0 0 hn c hc

/-! ## Meeting and merging -/

theorem un_add : ∀ (a b : ℕ) (x : Z2), un (a + b) x = un a x + un b (Tn a x) := by
  intro a
  induction a with
  | zero => intro b x; simp [un, Tn]
  | succ a ih =>
    intro b x; rw [show a + 1 + b = (a + b) + 1 by omega]; simp only [un, Tn]; rw [ih]; ring

/-- The integer trajectories from `h` and `3^p h + z` meet with balanced odd counts by time `n`. -/
def MeetU (n p : ℕ) (z : ℤ) (h : ℕ) : Prop :=
  ∃ t ≤ n, Collatz.Tn t h = Collatz.Tn t (3 ^ p * h + z) ∧ Collatz.un t h = p + Collatz.un t (3 ^ p * h + z)

/-- **The unequal-exponent estimate of Appendix A**, as a hypothesis: for `H` uniform modulo `2^n`, the probability
that `H` and `3^p H + z` have not met with balanced odd counts by time `n` is at most
`C (1 + p + √log(2 + |z|)) / √n`. -/
def CoalescenceU (C : ℝ) : Prop :=
  ∀ (n p : ℕ) (z : ℤ), 0 < n →
    ((univ.filter (fun h : Fin (2 ^ n) => ¬ MeetU n p z h)).card : ℝ) ≤
      C * (1 + p + Real.sqrt (Real.log (2 + |(z : ℝ)|))) / Real.sqrt n * 2 ^ n

theorem shift_at (t n : ℕ) (ht : t ≤ n) (x : ℤ) (j : Z2) :
    Tn t ((x : Z2) + 2 ^ n * j) = (Collatz.Tn t x : Z2) + 3 ^ Collatz.un t x * (2 ^ (n - t) * j) ∧
      un t ((x : Z2) + 2 ^ n * j) = Collatz.un t x := by
  have e : (x : Z2) + 2 ^ n * j = x + 2 ^ t * (2 ^ (n - t) * j) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ht]
  rw [e, Tn_shift, un_shift, (Tn_cast t x).1, (Tn_cast t x).2]
  exact ⟨rfl, rfl⟩

/-- If the trajectories meet, the two records give the same record after the chunk. -/
theorem merge_of_meet (X : Rec) (p : ℕ) (z : ℤ) (n : ℕ) (s : ℤ) (r : Z2)
    (hm : MeetU n p z (rep n (X.1 + p3 X.2 * r))) :
    chunkRec n s r X = chunkRec n s r (3 ^ p * X.1 + z, X.2 + p) := by
  set x := X.1 + p3 X.2 * r
  have hy : (3 ^ p * X.1 + z) + p3 (X.2 + p) * r = 3 ^ p * x + z := by
    simp only [x]; rw [p3_add, p3_nat]; ring
  obtain ⟨j, hj⟩ := rep_spec n x
  set h := rep n x
  have hx : x = ((h : ℤ) : Z2) + 2 ^ n * j := by push_cast; linear_combination hj
  have hy' : 3 ^ p * x + z = (((3 ^ p * h + z : ℤ)) : Z2) + 2 ^ n * (3 ^ p * j) := by
    rw [hx]; push_cast; ring
  obtain ⟨t, ht, hT, hU⟩ := hm
  obtain ⟨sx1, sx2⟩ := shift_at t n ht h j
  obtain ⟨sy1, sy2⟩ := shift_at t n ht (3 ^ p * h + z) (3 ^ p * j)
  have hTt : Tn t x = Tn t (3 ^ p * x + z) := by
    rw [hy', hx, sx1, sy1]
    push_cast at hT ⊢
    rw [hT, hU]; push_cast; rw [pow_add]; ring
  have hUt : un t x = p + un t (3 ^ p * x + z) := by
    rw [hy', hx, sx2, sy2]; push_cast at hU ⊢; exact hU
  have hn : n = t + (n - t) := by omega
  have hTn : Tn n x = Tn n (3 ^ p * x + z) := by rw [hn, Tn_add, Tn_add, hTt]
  have hUn : un n x = p + un n (3 ^ p * x + z) := by rw [hn, un_add, un_add, hUt, hTt]; ring
  simp only [chunkRec]
  rw [hy]
  refine Prod.ext hTn ?_
  simp only; rw [hUn]; push_cast; ring

/-- The residues where `X` and `Y = 3^p X + z` do not merge are at most the non-meeting `h`. -/
theorem count_nomerge (X : Rec) (p : ℕ) (z : ℤ) (n : ℕ) (s : ℤ) :
    (univ.filter (fun r : Fin (2 ^ n) =>
      chunkRec n s ((r : ℕ) : Z2) X ≠ chunkRec n s ((r : ℕ) : Z2) (3 ^ p * X.1 + z, X.2 + p))).card ≤
    (univ.filter (fun h : Fin (2 ^ n) => ¬ MeetU n p z h)).card := by
  apply Finset.card_le_card_of_injOn (amap n X.1 X.2)
  · intro r hr
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hr ⊢
    intro hm
    exact hr (merge_of_meet X p z n s _ hm)
  · intro r _ r' _ h; exact (amap_bij n X.1 X.2).1 h

/-! ## Splitting a chunk, and the integer displacement of two copies -/

theorem chunk_split (n1 n2 : ℕ) (s : ℤ) (r1 r2 : Z2) (X : Rec) :
    chunkRec (n1 + n2) s (r1 + 2 ^ n1 * r2) X = chunkRec n2 s r2 (chunkRec n1 0 r1 X) := by
  apply rec_eq_of_value
  intro H
  have h1 := run_value [(n1 + n2, s, r1 + 2 ^ n1 * r2)] X H
  have h2 := run_value [(n1, 0, r1), (n2, s, r2)] X H
  simp only [runRec, pack, len, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    neg_zero] at h1 h2
  rw [← h1, ← h2]
  congr 2
  simp only [p3]; rw [pow_add]; simp; ring

theorem run_un : ∀ (P : List Chunk) (x : Rec) (H : Z2),
    (un (len P) (x.1 + p3 x.2 * pack P H) : ℤ) = (runRec P x).2 - x.2 + ssum P := by
  intro P
  induction P with
  | nil => intro x H; simp [len, un, runRec, ssum]
  | cons ch P ih =>
    intro x H
    rw [len_cons, un_add, pack]
    have hv := chunkRec_value ch.1 ch.2.1 ch.2.2 x (pack P H)
    have hu : un ch.1 (x.1 + p3 x.2 * (ch.2.2 + 2 ^ ch.1 * p3 (-ch.2.1) * pack P H)) =
        un ch.1 (x.1 + p3 x.2 * ch.2.2) := (chunk ch.1 x.1 ch.2.2 x.2 ch.2.1 (pack P H)).2
    rw [hv, hu]
    push_cast
    rw [ih, runRec, ssum_cons]
    simp only [chunkRec]
    ring

/-- **The integer displacement of two copies** (Step 4).  Records started at `v` and `v + δ` with the same exponent
`α`, run through a common program `P` of `n = len P` steps.  If the second ends `p` above the first and
`3^(u_Y) δ = D` is an integer (`u_Y` its odd count), then `Y = 3^p X + z` with `z ∈ ℤ` and
`2^n |z| ≤ |D| + 3^n + 3^(p + n)`. -/
theorem copies (P : List Chunk) (v δ : Z2) (α : ℤ) (p : ℕ)
    (hp : (runRec P (v + δ, α)).2 = (runRec P (v, α)).2 + p) (D : ℤ)
    (hD : (3 : Z2) ^ un (len P) ((v + δ) + p3 α * pack P 0) * δ = D) :
    ∃ z : ℤ, (runRec P (v + δ, α)).1 = 3 ^ p * (runRec P (v, α)).1 + z ∧
      2 ^ len P * |z| ≤ |D| + 3 ^ len P + 3 ^ (p + len P) := by
  set n := len P
  set X := runRec P (v, α)
  set Y := runRec P (v + δ, α)
  set x0 := v + p3 α * pack P 0
  set y0 := (v + δ) + p3 α * pack P 0
  obtain ⟨GX, hGX, hGXb⟩ := affine_form' n x0
  obtain ⟨GY, hGY, hGYb⟩ := affine_form' n y0
  have vX : Tn n x0 = X.1 := by
    have h := run_value P (v, α) 0; simp only [mul_zero, add_zero] at h; exact h
  have vY : Tn n y0 = Y.1 := by
    have h := run_value P (v + δ, α) 0; simp only [mul_zero, add_zero] at h; exact h
  have uX : (un n x0 : ℤ) = X.2 - α + ssum P := run_un P (v, α) 0
  have uY : (un n y0 : ℤ) = Y.2 - α + ssum P := run_un P (v + δ, α) 0
  set uXn := un n x0
  set uYn := un n y0
  have huXY : uYn = uXn + p := by
    have : (uYn : ℤ) = uXn + p := by rw [uY, uX, hp]; ring
    exact_mod_cast this
  have key : (2 : Z2) ^ n * (Y.1 - 3 ^ p * X.1) = ((D + GY - 3 ^ p * GX : ℤ) : Z2) := by
    have h4 : (3 : Z2) ^ uYn = 3 ^ p * 3 ^ uXn := by rw [huXY, pow_add, mul_comm]
    have hy0 : y0 = x0 + δ := by simp only [y0, x0]; ring
    rw [← vX, ← vY]
    push_cast
    linear_combination hGY - 3 ^ p * hGX + hD + h4 * x0 + 3 ^ uYn * hy0
  obtain ⟨z, hz, hz2⟩ := int_of_two_pow_mul n _ _ key
  refine ⟨z, by linear_combination hz, ?_⟩
  have hb : |D + GY - 3 ^ p * (GX : ℤ)| ≤ |D| + 3 ^ n + 3 ^ (p + n) := by
    have h1' : GY ≤ 3 ^ n := le_trans (Nat.le_add_right _ _) hGYb
    have h2' : GX ≤ 3 ^ n := le_trans (Nat.le_add_right _ _) hGXb
    have h1 : (GY : ℤ) ≤ 3 ^ n := by exact_mod_cast h1'
    have h2 : (GX : ℤ) ≤ 3 ^ n := by exact_mod_cast h2'
    have h5 : (0 : ℤ) ≤ 3 ^ p := by positivity
    have h6 : (3 : ℤ) ^ p * GX ≤ 3 ^ (p + n) := by rw [pow_add]; exact mul_le_mul_of_nonneg_left h2 h5
    have h7 : (0 : ℤ) ≤ 3 ^ p * GX := by positivity
    have h8 := abs_nonneg D
    have h9 := neg_abs_le D
    have h10 := le_abs_self D
    rw [abs_le]; constructor <;> linarith [(Int.natCast_nonneg GY)]
  rw [← abs_of_pos (by positivity : (0 : ℤ) < 2 ^ n), ← abs_mul, hz2]
  exact hb

end Collatz.Adic
