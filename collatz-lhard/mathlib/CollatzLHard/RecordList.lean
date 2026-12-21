import CollatzLHard.Records
import CollatzLHard.Lemma2

/-!
# Lists of records, one history, and the pair moves on 2-adic records

* `chunkRec k s r`: the substitution (3)–(4) acting on one record `(b, a)`.
* `Hist x t G`: the list `x` arises from one history of `t` steps.  Concretely, `2^t b_i = G_i + 3^(a_i) γ` for a
  common `γ ∈ ℤ_[2]` and natural numbers `G_i`.  `B_i = G_i / 2^t` is the draft's additive term `B_t` (Step 1).
  The initial list `3^(α_i) H₀` has `t = 0`, `G = 0`.
* `hist_chunk`: a chunk keeps the invariant, with `G_i' = 3^(u_i) G_i + 2^t g_i` and `g_i ≤ 3^k − 2^k`, so
  `B_i' ≤ 3^(u_i) 2^(−k) B_i + (3/2)^k`.
* `hist_pair`: the integer relation (5) inside one list: if `a_j = a_i + d`, then `b_j = 3^d b_i + c` with `c` an
  integer, `2^t c = G_j − 3^d G_i`, hence `|c| ≤ B_j + 3^d B_i`.
* `mstep_sound`, `reach_sound`: Lemma 2's moves are what happens to 2-adic records.
-/

namespace Collatz.Adic

/-- A record `b + 3^a H`. -/
abbrev Rec := Z2 × ℤ

/-- The substitution (3)–(4) on one record. -/
noncomputable def chunkRec (k : ℕ) (s : ℤ) (r : Z2) (x : Rec) : Rec :=
  (Tn k (x.1 + p3 x.2 * r), x.2 + un k (x.1 + p3 x.2 * r) - s)

/-- The value of the new record at `H'` is the value of the old record after `k` steps at `H = r + 2^k 3^(−s) H'`. -/
theorem chunkRec_value (k : ℕ) (s : ℤ) (r : Z2) (x : Rec) (H' : Z2) :
    Tn k (x.1 + p3 x.2 * (r + 2 ^ k * p3 (-s) * H')) = (chunkRec k s r x).1 + p3 (chunkRec k s r x).2 * H' :=
  (chunk k x.1 r x.2 s H').1

theorem un_le : ∀ (k : ℕ) (x : Z2), un k x ≤ k := by
  intro k
  induction k with
  | zero => intro x; simp [un]
  | succ k ih => intro x; simp only [un]; have := par_le x; have := ih (T x); omega

/-- (2) on `ℤ_[2]`, with both bounds: `2^k T^k(x) = 3^(u_k(x)) x + G`, `G + 2^k ≤ 3^k`. -/
theorem affine_form' (k : ℕ) : ∀ x : Z2, ∃ G : ℕ, 2 ^ k * Tn k x = 3 ^ un k x * x + G ∧ G + 2 ^ k ≤ 3 ^ k := by
  induction k with
  | zero => intro x; exact ⟨0, by simp [Tn, un]⟩
  | succ k ih =>
    intro x
    obtain ⟨G, hG, hb⟩ := ih (T x)
    have hu := un_le k (T x)
    have hp := par_le x
    refine ⟨3 ^ un k (T x) * par x + 2 * G, ?_, ?_⟩
    · simp only [Tn, un]
      have h2T := two_T x
      calc (2 : Z2) ^ (k + 1) * Tn k (T x) = 2 * (2 ^ k * Tn k (T x)) := by ring
        _ = 2 * (3 ^ un k (T x) * T x + G) := by rw [hG]
        _ = 3 ^ un k (T x) * (2 * T x) + 2 * G := by ring
        _ = _ := by rw [h2T]; push_cast; ring
    · have h3 : 3 ^ un k (T x) ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hu
      have : 3 ^ un k (T x) * par x ≤ 3 ^ k := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h | h <;> simp [h, h3]
      rw [pow_succ, pow_succ]
      omega

/-! ## One history -/

/-- The list `x` arises from one history of `t` steps: `2^t b_i = G_i + 3^(a_i) γ`. -/
def Hist {m : ℕ} (x : Fin m → Rec) (t : ℕ) (G : Fin m → ℕ) : Prop :=
  ∃ γ : Z2, ∀ i, (2 : Z2) ^ t * (x i).1 = (G i : Z2) + p3 (x i).2 * γ

theorem hist_init {m : ℕ} (α : Fin m → ℤ) : Hist (fun i => ((0 : Z2), α i)) 0 (fun _ => 0) :=
  ⟨0, fun i => by simp⟩

/-- A chunk keeps the history invariant; `B_i' ≤ 3^(u_i) 2^(−k) B_i + (3/2)^k`. -/
theorem hist_chunk {m : ℕ} {x : Fin m → Rec} {t : ℕ} {G : Fin m → ℕ} (h : Hist x t G) (k : ℕ) (s : ℤ) (r : Z2) :
    ∃ G' : Fin m → ℕ, Hist (fun i => chunkRec k s r (x i)) (t + k) G' ∧
      ∀ i, G' i + 2 ^ t * 2 ^ k ≤ 3 ^ un k ((x i).1 + p3 (x i).2 * r) * G i + 2 ^ t * 3 ^ k := by
  obtain ⟨γ, hγ⟩ := h
  choose g hg hgb using fun i => affine_form' k ((x i).1 + p3 (x i).2 * r)
  refine ⟨fun i => 3 ^ un k ((x i).1 + p3 (x i).2 * r) * G i + 2 ^ t * g i, ⟨p3 s * (γ + 2 ^ t * r), ?_⟩, ?_⟩
  · intro i
    simp only [chunkRec]
    have hgi := hg i
    set u := un k ((x i).1 + p3 (x i).2 * r)
    have e1 : p3 ((x i).2 + u - s) * (p3 s * (γ + 2 ^ t * r)) = p3 (x i).2 * 3 ^ u * (γ + 2 ^ t * r) := by
      rw [← mul_assoc, ← p3_add, show (x i).2 + u - s + s = (x i).2 + u by ring, p3_add, p3_nat]
    rw [e1, pow_add]
    push_cast
    linear_combination (2 : Z2) ^ t * hgi + (3 : Z2) ^ u * hγ i
  · intro i
    have := hgb i
    have h2 : 2 ^ t * (g i + 2 ^ k) ≤ 2 ^ t * 3 ^ k := Nat.mul_le_mul_left _ this
    nlinarith

/-- **Relation (5) inside one list**, with the size of the displacement: if `a_j = a_i + d` then `b_j = 3^d b_i + c`
with `c ∈ ℤ` and `2^t c = G_j − 3^d G_i`. -/
theorem hist_pair {m : ℕ} {x : Fin m → Rec} {t : ℕ} {G : Fin m → ℕ} (h : Hist x t G) (i j : Fin m) (d : ℕ)
    (hd : (x j).2 = (x i).2 + d) :
    ∃ c : ℤ, (x j).1 = 3 ^ d * (x i).1 + c ∧ 2 ^ t * c = (G j : ℤ) - 3 ^ d * G i := by
  obtain ⟨γ, hγ⟩ := h
  have key : (2 : Z2) ^ t * ((x j).1 - 3 ^ d * (x i).1) = (((G j : ℤ) - 3 ^ d * G i : ℤ) : Z2) := by
    have e : p3 (x j).2 = 3 ^ d * p3 (x i).2 := by rw [hd, p3_add, p3_nat]; ring
    have h1 := hγ j
    have h2 := hγ i
    rw [e] at h1
    push_cast
    linear_combination h1 - 3 ^ d * h2
  obtain ⟨c, hc, hc2⟩ := int_of_two_pow_mul t _ _ key
  exact ⟨c, by linear_combination hc, hc2⟩

/-- The size bound `|c| ≤ B_j + 3^d B_i` with `B = G / 2^t`. -/
theorem abs_pair_le {t : ℕ} {Gi Gj : ℕ} {d : ℕ} {c : ℤ} (h : 2 ^ t * c = (Gj : ℤ) - 3 ^ d * Gi) :
    |(c : ℝ)| ≤ Gj / 2 ^ t + 3 ^ d * (Gi / 2 ^ t) := by
  have h' : (2 : ℝ) ^ t * c = Gj - 3 ^ d * Gi := by exact_mod_cast h
  have hp : (0 : ℝ) < 2 ^ t := by positivity
  have hc : (c : ℝ) = Gj / 2 ^ t - 3 ^ d * (Gi / 2 ^ t) := by field_simp; linarith
  rw [hc]
  have h1 : (0 : ℝ) ≤ Gj / 2 ^ t := by positivity
  have h2 : (0 : ℝ) ≤ 3 ^ d * (Gi / 2 ^ t) := by positivity
  rw [abs_le]; constructor <;> linarith

/-! ## Lemma 2's moves on 2-adic records -/

theorem par_pow_mul_add_int (X : Z2) (d : ℕ) (c : ℤ) :
    par (3 ^ d * X + c) = if ((par X : ℤ) + c) % 2 = 0 then 0 else 1 := by
  obtain ⟨m, hm⟩ := two_dvd_sub_par X
  have e : (3 : Z2) ^ d * X + c = (((3 ^ d * (par X : ℤ) + c : ℤ)) : Z2) + 2 * (3 ^ d * m) := by
    have hX : X = (par X : Z2) + 2 * m := by linear_combination hm
    push_cast; linear_combination (3 : Z2) ^ d * hX
  rw [e, par_add_two_mul, par_cast, Collatz.par_pow_mul_add]
  unfold Collatz.par
  rfl

theorem pair_step (X : Z2) (c : ℤ) (d d' x y : ℕ) (hx : par X = x) (hy : par (3 ^ d * X + c) = y)
    (hd : y + d = d' + x) :
    2 * (T (3 ^ d * X + c) - 3 ^ d' * T X) = ((3 ^ y * c + y - 3 ^ d' * x : ℤ) : Z2) := by
  have hY := two_T (3 ^ d * X + c)
  have hX := two_T X
  rw [hx] at hX; rw [hy] at hY
  have e3 : (3 : Z2) ^ y * 3 ^ d = 3 ^ d' * 3 ^ x := by rw [← pow_add, ← pow_add, hd]
  push_cast
  linear_combination hY - 3 ^ d' * hX + X * e3

/-- `mstep` is what happens to 2-adic records. -/
theorem mstep_sound (X : Z2) (c : ℤ) (d d' : ℕ) (c' : ℤ) (hs : L2.mstep d c (par X) = some (d', c')) :
    T (3 ^ d * X + c) = 3 ^ d' * T X + c' := by
  unfold L2.mstep at hs
  have hy := par_pow_mul_add_int X d c
  generalize hyv : (if ((par X : ℕ) + c : ℤ) % 2 = 0 then 0 else 1 : ℕ) = y at hs hy
  dsimp only at hs
  split at hs
  · rename_i hle
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have h2 := pair_step X c d (d + y - par X) (par X) y rfl hy (by omega)
    -- the integer on the right is even
    have hev : (3 ^ y * c + y - 3 ^ (d + y - par X) * (par X : ℤ)) % 2 = 0 := by
      rw [← two_dvd_cast]; rw [← h2]; exact dvd_mul_right _ _
    have e : ((3 ^ y * c + y - 3 ^ (d + y - par X) * (par X : ℤ) : ℤ) : Z2) =
        2 * (((3 ^ y * c + y - 3 ^ (d + y - par X) * (par X : ℤ)) / 2 : ℤ) : Z2) := by
      rw [← Int.cast_two (R := Z2), ← Int.cast_mul]; congr 1; omega
    rw [e] at h2
    have := cancel_two h2
    linear_combination this
  · simp at hs

theorem par_iff (X : Z2) (c : ℤ) (x : ℕ) (hx : x ≤ 1) :
    par X = x ↔ par (X + c) = (if ((x : ℤ) + c) % 2 = 0 then 0 else 1) := by
  have h := par_pow_mul_add_int X 0 c
  simp only [pow_zero, one_mul] at h
  rw [h]
  have hp := par_le X
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h1 | h1 <;> rw [h1] <;>
    by_cases h3 : ((0 : ℕ) + c : ℤ) % 2 = 0 <;> by_cases h4 : ((1 : ℕ) + c : ℤ) % 2 = 0 <;> simp_all <;> omega

/-- **Soundness of Lemma 2 on 2-adic records**: along a reachable path, both records' parity sequences are fixed
(prescribing one forces the other) and the final relation holds in the orientation recorded by `s`. -/
theorem reach_sound {k : ℕ} {s : Bool} {p q : ℕ × ℤ} (h : L2.Reach k s p q) :
    ∃ px py : ℕ → ℕ, (∀ i, px i ≤ 1 ∧ py i ≤ 1) ∧ ∀ X Y : Z2, Y = 3 ^ p.1 * X + p.2 →
      ((∀ i < k, par (Tn i X) = px i) ∨ (∀ i < k, par (Tn i Y) = py i)) →
      (∀ i < k, par (Tn i X) = px i) ∧ (∀ i < k, par (Tn i Y) = py i) ∧
      (if s then Tn k X = 3 ^ q.1 * Tn k Y + q.2 else Tn k Y = 3 ^ q.1 * Tn k X + q.2) := by
  induction h with
  | refl p =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun X Y hY _ => ⟨by simp, by simp, ?_⟩⟩
    simp [Tn, hY]
  | @step d c x p q k s hx hm _ ih =>
    obtain ⟨px, py, hb, ih⟩ := ih
    obtain ⟨d', c'⟩ := p
    let y : ℕ := if ((x : ℤ) + c) % 2 = 0 then 0 else 1
    refine ⟨fun i => if i = 0 then x else px (i - 1), fun i => if i = 0 then y else py (i - 1), ?_, ?_⟩
    · intro i
      rcases i with _ | i
      · simp only [ite_true, y]; constructor; exact hx; split_ifs <;> omega
      · simpa using hb i
    intro X Y hY hor
    simp only at hY
    have key : par X = x ↔ par Y = y := by
      rw [hY]
      have h1 := par_pow_mul_add_int X d c
      have h2 := par_pow_mul_add_int X 0 c
      simp only [pow_zero, one_mul] at h2
      rw [h1, ← h2]
      exact par_iff X c x hx
    have hx0 : par X = x := by
      rcases hor with h | h
      · simpa [Tn] using h 0 (by omega)
      · exact key.mpr (by simpa [Tn] using h 0 (by omega))
    have hT : T Y = 3 ^ d' * T X + c' := by rw [hY]; exact mstep_sound X c d d' c' (by rw [hx0]; exact hm)
    have hor' : (∀ i < k, par (Tn i (T X)) = px i) ∨ (∀ i < k, par (Tn i (T Y)) = py i) := by
      rcases hor with h | h
      · left; intro i hi; simpa [Tn] using h (i + 1) (by omega)
      · right; intro i hi; simpa [Tn] using h (i + 1) (by omega)
    obtain ⟨h1, h2, h3⟩ := ih (T X) (T Y) hT hor'
    refine ⟨?_, ?_, by simpa [Tn] using h3⟩
    · intro i hi
      rcases i with _ | i
      · simpa [Tn] using hx0
      · simpa [Tn] using h1 i (by omega)
    · intro i hi
      rcases i with _ | i
      · simpa [Tn] using key.mp hx0
      · simpa [Tn] using h2 i (by omega)
  | @swap c k s q _ ih =>
    obtain ⟨px, py, hb, ih⟩ := ih
    refine ⟨py, px, fun i => (hb i).symm, fun X Y hY hor => ?_⟩
    simp only [pow_zero, one_mul] at hY
    obtain ⟨h1, h2, h3⟩ := ih Y X (by rw [hY]; push_cast; ring) hor.symm
    refine ⟨h2, h1, ?_⟩
    cases s <;> simpa using h3

end Collatz.Adic
