import CollatzLHard.Records
import CollatzLHard.Lemma2
import CollatzLHard.Lemma1Adic
import CollatzLHard.Tracking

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

/-!
# Programs of chunks, and Lemma 2 as a program on records

* `runRec P x`: run a list of chunks `(k, s, r)` on a record; `pack P H`: the unrolled substitution;
  `run_value`: after `len P` steps the value at `pack P H` is the final record's value at `H`.
* `rec_eq_of_value`: two records with the same value at every `H` are equal (`p3` is injective).
* `prescribe`: one-step chunks with residues in `{0, 1}` prescribe any parity sequence of a record.
* `pair_program`: **Lemma 2 on records.**  If `Y = 3^d X + c` and `Reach k s (d, c) (d', c')`, then `k` one-step
  chunks (`s = 0`) take the two records to a pair related by `(d', c')`, in the orientation `s`.
-/

namespace Collatz.Adic

/-- A chunk `(k, s, r)`. -/
abbrev Chunk := ℕ × ℤ × Z2

noncomputable def runRec : List Chunk → Rec → Rec
  | [], x => x
  | ch :: P, x => runRec P (chunkRec ch.1 ch.2.1 ch.2.2 x)

noncomputable def pack : List Chunk → Z2 → Z2
  | [], H => H
  | ch :: P, H => ch.2.2 + 2 ^ ch.1 * p3 (-ch.2.1) * pack P H

def len (P : List Chunk) : ℕ := (P.map Prod.fst).sum

theorem len_cons (ch : Chunk) (P : List Chunk) : len (ch :: P) = ch.1 + len P := by simp [len]

theorem len_append (P Q : List Chunk) : len (P ++ Q) = len P + len Q := by simp [len]

theorem Tn_add : ∀ (a b : ℕ) (x : Z2), Tn (a + b) x = Tn b (Tn a x) := by
  intro a
  induction a with
  | zero => intro b x; simp [Tn]
  | succ a ih => intro b x; rw [show a + 1 + b = (a + b) + 1 by omega]; simp only [Tn]; rw [ih]

theorem run_value : ∀ (P : List Chunk) (x : Rec) (H : Z2),
    Tn (len P) (x.1 + p3 x.2 * pack P H) = (runRec P x).1 + p3 (runRec P x).2 * H := by
  intro P
  induction P with
  | nil => intro x H; simp [len, pack, runRec, Tn]
  | cons ch P ih =>
    intro x H
    rw [len_cons, Tn_add, pack, chunkRec_value, runRec, ih]

theorem runRec_append : ∀ (P Q : List Chunk) (x : Rec), runRec (P ++ Q) x = runRec Q (runRec P x) := by
  intro P
  induction P with
  | nil => intro Q x; rfl
  | cons ch P ih => intro Q x; simp only [List.cons_append, runRec]; rw [ih]

theorem three_pow_ne_one (n : ℕ) (hn : n ≠ 0) : (3 : Z2) ^ n ≠ 1 := by
  intro h
  have h' : (((3 ^ n : ℕ) : ℤ) : Z2) = ((1 : ℤ) : Z2) := by push_cast; exact h
  have := Int.cast_injective (α := Z2) h'
  have h3 : 3 ^ n = 1 := by exact_mod_cast this
  have : 1 < 3 ^ n := Nat.one_lt_pow hn (by norm_num)
  omega

theorem p3_inj {a b : ℤ} (h : p3 a = p3 b) : a = b := by
  have h1 : p3 (a - b) = 1 := by
    have := congrArg (· * p3 (-b)) h
    rw [← p3_add, ← p3_add, add_neg_cancel] at this
    rw [sub_eq_add_neg, this]; simp [p3]
  by_contra hne
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
  · have h2 : p3 (-(a - b)) = 1 := by
      have := p3_mul_neg (a - b); rw [h1, one_mul] at this; exact this
    have : ((-(a - b)).toNat : ℤ) = -(a - b) := Int.toNat_of_nonneg (by omega)
    rw [← this, p3_nat] at h2
    exact three_pow_ne_one _ (by omega) h2
  · have : ((a - b).toNat : ℤ) = a - b := Int.toNat_of_nonneg (by omega)
    rw [← this, p3_nat] at h1
    exact three_pow_ne_one _ (by omega) h1

/-- Records with the same value everywhere are equal. -/
theorem rec_eq_of_value {x y : Rec} (h : ∀ H : Z2, x.1 + p3 x.2 * H = y.1 + p3 y.2 * H) : x = y := by
  have h0 := h 0
  have h1 := h 1
  simp only [mul_zero, add_zero, mul_one] at h0 h1
  have : p3 x.2 = p3 y.2 := by rw [h0] at h1; exact add_left_cancel h1
  exact Prod.ext h0 (p3_inj this)

theorem not_two_dvd_p3 (a : ℤ) : ¬ (2 : Z2) ∣ p3 a := by
  intro h
  apply not_two_dvd_one
  rw [← p3_mul_neg a]
  exact dvd_mul_of_dvd_left h _

/-- **Prescribing parities** with one-step chunks. -/
theorem prescribe : ∀ (k : ℕ) (q : ℕ → ℕ), (∀ i, q i ≤ 1) → ∀ X : Rec,
    ∃ P : List Chunk, P.length = k ∧ (∀ ch ∈ P, ch.1 = 1 ∧ ch.2.1 = 0) ∧
      ∀ H : Z2, ∀ i < k, par (Tn i (X.1 + p3 X.2 * pack P H)) = q i := by
  intro k
  induction k with
  | zero => intro q _ X; exact ⟨[], rfl, by simp, fun _ i hi => absurd hi (by omega)⟩
  | succ k ih =>
    intro q hq X
    -- the first residue
    obtain ⟨r, hr⟩ : ∃ r : Z2, par (X.1 + p3 X.2 * r) = q 0 := by
      by_cases h : par X.1 = q 0
      · exact ⟨0, by simpa using h⟩
      · refine ⟨1, ?_⟩
        rw [mul_one, par_add_odd _ _ (not_two_dvd_p3 X.2)]
        have := par_le X.1; have := hq 0; omega
    obtain ⟨P, hlen, hP, hpar⟩ := ih (fun i => q (i + 1)) (fun i => hq _) (chunkRec 1 0 r X)
    refine ⟨(1, 0, r) :: P, by simp [hlen], ?_, ?_⟩
    · intro ch hch
      rcases List.mem_cons.mp hch with rfl | h
      · simp
      · exact hP ch h
    · intro H i hi
      have hv : X.1 + p3 X.2 * pack ((1, 0, r) :: P) H = (X.1 + p3 X.2 * r) + 2 * (p3 X.2 * pack P H) := by
        simp only [pack, pow_one, neg_zero]; simp [p3]; ring
      rcases i with _ | i
      · rw [hv]; simp only [Tn]; rw [par_add_two_mul, hr]
      · have := chunkRec_value 1 0 r X (pack P H)
        simp only [pow_one, neg_zero] at this
        have e : Tn (i + 1) (X.1 + p3 X.2 * pack ((1, 0, r) :: P) H) =
            Tn i ((chunkRec 1 0 r X).1 + p3 (chunkRec 1 0 r X).2 * pack P H) := by
          rw [show i + 1 = 1 + i by omega, Tn_add, ← this]
          congr 2
        rw [e]
        exact hpar H i (by omega)

theorem len_of_unit : ∀ (P : List Chunk), (∀ ch ∈ P, ch.1 = 1 ∧ ch.2.1 = 0) → len P = P.length := by
  intro P
  induction P with
  | nil => intro _; rfl
  | cons ch P ih =>
    intro h
    rw [len_cons, (h ch (by simp)).1, ih (fun c hc => h c (by simp [hc]))]
    simp; ring

/-- **Lemma 2 on records.** -/
theorem pair_program {k : ℕ} {s : Bool} {d d' : ℕ} {c c' : ℤ} (h : L2.Reach k s (d, c) (d', c'))
    (X Y : Rec) (hY : Y.2 = X.2 + d) (hb : Y.1 = 3 ^ d * X.1 + c) :
    ∃ P : List Chunk, P.length = k ∧ len P = k ∧ (∀ ch ∈ P, ch.1 = 1 ∧ ch.2.1 = 0) ∧
      if s then (runRec P X).2 = (runRec P Y).2 + d' ∧ (runRec P X).1 = 3 ^ d' * (runRec P Y).1 + c'
      else (runRec P Y).2 = (runRec P X).2 + d' ∧ (runRec P Y).1 = 3 ^ d' * (runRec P X).1 + c' := by
  obtain ⟨px, py, hpb, hsound⟩ := reach_sound h
  obtain ⟨P, hlen, hP, hpar⟩ := prescribe k px (fun i => (hpb i).1) X
  have hl : len P = k := by rw [len_of_unit P hP, hlen]
  refine ⟨P, hlen, hl, hP, ?_⟩
  have hrel : ∀ H : Z2, Y.1 + p3 Y.2 * pack P H = 3 ^ d * (X.1 + p3 X.2 * pack P H) + c := by
    intro H; rw [hb, hY, p3_add, p3_nat]; ring
  have key := fun H => (hsound _ _ (hrel H) (Or.inl (hpar H))).2.2
  have vX := fun H => run_value P X H
  have vY := fun H => run_value P Y H
  rw [hl] at vX vY
  cases s
  · simp only [Bool.false_eq_true, ite_false] at key ⊢
    have : runRec P Y = (3 ^ d' * (runRec P X).1 + c', (runRec P X).2 + d') := by
      apply rec_eq_of_value
      intro H
      have := key H
      rw [vX, vY] at this
      rw [this, p3_add, p3_nat]; simp only; ring
    rw [this]; exact ⟨rfl, rfl⟩
  · simp only [ite_true] at key ⊢
    have : runRec P X = (3 ^ d' * (runRec P Y).1 + c', (runRec P Y).2 + d') := by
      apply rec_eq_of_value
      intro H
      have := key H
      rw [vX, vY] at this
      rw [this, p3_add, p3_nat]; simp only; ring
    rw [this]; exact ⟨rfl, rfl⟩

end Collatz.Adic

/-!
# Steering lists of records, and following a separated path (Section 4.1)

* `Steering L ρ w C`: the conclusion of Lemma 1 (`lemma1_adic` gives it for `L = Lw K w`, `ρ = w^(−4)`).
* `chunkList`: one chunk applied to every record of a list; `expo_chunk`: an `L`-step chunk centred by `s = L/2`
  moves the exponent vector by the centred odd-count vector.
* `track_one`: one steering chunk keeps the tracking error at most `E = δ²/ρ + δ` while the target moves by at most
  `ρ/4`, provided the target keeps separations `> L + 2E` and stays `E` inside the exponent window.
* `track`: **Section 4.1**: by induction, a whole path is followed with error at most `E`, every chunk satisfying the
  count bounds.
-/

namespace Collatz.Adic

open Finset

/-- The conclusion of Lemma 1. -/
def Steering (L : ℕ) (ρ : ℝ) (w C : ℕ) : Prop :=
  ∀ {m : ℕ} (b : Fin m → Z2) (a : Fin m → ℤ) (c : ℤ), 1 ≤ m → m ≤ w →
    (∀ i, c ≤ a i ∧ a i ≤ c + (w ^ C : ℕ)) → (∀ i j, i ≠ j → (L : ℤ) < |a i - a j|) →
    Metric.closedBall 0 ρ ⊆ convexHull ℝ (uvecA b a L '' {H | PermittedA b a L H})

theorem steering_of_coalescence (C0 : ℝ) (hC0 : 0 ≤ C0) (hcoal : Coalescence C0) :
    ∃ K : ℕ, 17 ≤ K ∧ ∀ C : ℕ, ∃ w0 : ℕ, ∀ w, w0 ≤ w → Steering (Lw K w) (1 / (w : ℝ) ^ 4) w C := by
  obtain ⟨K, hK17, hK⟩ := lemma1_adic C0 hC0 hcoal
  exact ⟨K, hK17, fun C => by obtain ⟨w0, h⟩ := hK C; exact ⟨w0, fun w hw => fun b a c h1 h2 h3 h4 => h w hw b a c h1 h2 h3 h4⟩⟩

/-- The exponent vector of a list. -/
noncomputable def expo {m : ℕ} (x : Fin m → Rec) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 _).symm (fun i => ((x i).2 : ℝ))

/-- One chunk applied to every record. -/
noncomputable def chunkList (k : ℕ) (s : ℤ) (r : Z2) {m : ℕ} (x : Fin m → Rec) : Fin m → Rec :=
  fun i => chunkRec k s r (x i)

theorem expo_chunk (L : ℕ) (hL : Even L) (r : Z2) {m : ℕ} (x : Fin m → Rec) :
    expo (chunkList L ((L / 2 : ℕ) : ℤ) r x) = expo x + uvecA (fun i => (x i).1) (fun i => (x i).2) L r := by
  obtain ⟨j, rfl⟩ := hL
  ext i
  simp only [expo, chunkList, chunkRec, uvecA, WithLp.equiv_symm_apply, PiLp.add_apply]
  rw [show (j + j) / 2 = j by omega]
  push_cast
  ring

theorem norm_uvecA_le {L : ℕ} {m : ℕ} (b : Fin m → Z2) (a : Fin m → ℤ) (H : Z2) (hP : PermittedA b a L H) :
    ‖uvecA b a L H‖ ≤ m * L / 10 := by
  have hc : ∀ i, |(uvecA b a L H) i| ≤ L / 10 := by
    intro i
    simp only [uvecA, WithLp.equiv_symm_apply]
    obtain ⟨h1, h2⟩ := hP i
    rw [abs_le]; constructor <;> linarith
  have hsq : ‖uvecA b a L H‖ ^ 2 ≤ m * (L / 10) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖(uvecA b a L H) i‖ ^ 2 ≤ ∑ _i : Fin m, ((L : ℝ) / 10) ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
      _ = m * (L / 10) ^ 2 := by simp
  by_cases hm : m = 0
  · subst hm
    have : ‖uvecA b a L H‖ ^ 2 ≤ 0 := by simpa using hsq
    have h0 : ‖uvecA b a L H‖ = 0 := by nlinarith [norm_nonneg (uvecA b a L H)]
    simp [h0]
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have : ‖uvecA b a L H‖ ^ 2 ≤ (m * L / 10) ^ 2 := by
      calc ‖uvecA b a L H‖ ^ 2 ≤ m * (L / 10) ^ 2 := hsq
        _ ≤ m * m * (L / 10) ^ 2 := by nlinarith [sq_nonneg ((L : ℝ) / 10)]
        _ = (m * L / 10) ^ 2 := by ring
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2 |>.trans' le_rfl

theorem coord_le_norm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) : |v i| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at this

/-- **One steering chunk** keeps the tracking error bounded. -/
theorem track_one {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 < ρ) (hL : Even L)
    {m : ℕ} (x : Fin m → Rec) (c : ℤ) (hm1 : 1 ≤ m) (hm : m ≤ w)
    (τ τ' : EuclideanSpace ℝ (Fin m)) (E δ : ℝ) (hδ : m * L / 10 + ρ / 4 ≤ δ) (hE : E = δ ^ 2 / ρ + δ)
    (he : ‖expo x - τ‖ ≤ E) (hv : ‖τ' - τ‖ ≤ ρ / 4)
    (hsep : ∀ i j, i ≠ j → (L : ℝ) + 2 * E < |τ i - τ j|)
    (hwin : ∀ i, (c : ℝ) + E ≤ τ i ∧ τ i ≤ c + (w ^ C : ℕ) - E) :
    ∃ r : Z2, PermittedA (fun i => (x i).1) (fun i => (x i).2) L r ∧
      ‖expo (chunkList L ((L / 2 : ℕ) : ℤ) r x) - τ'‖ ≤ E := by
  have hcoord : ∀ i, |((x i).2 : ℝ) - τ i| ≤ E := fun i =>
    (coord_le_norm (expo x - τ) i).trans he
  have hwin' : ∀ i, c ≤ (x i).2 ∧ (x i).2 ≤ c + (w ^ C : ℕ) := by
    intro i
    have h1 := abs_le.mp (hcoord i)
    have h2 := hwin i
    constructor
    · have : (c : ℝ) ≤ (x i).2 := by linarith
      exact_mod_cast this
    · have : ((x i).2 : ℝ) ≤ c + (w ^ C : ℕ) := by linarith
      exact_mod_cast this
  have hsep' : ∀ i j, i ≠ j → (L : ℤ) < |(x i).2 - (x j).2| := by
    intro i j hij
    have h1 := abs_le.mp (hcoord i)
    have h2 := abs_le.mp (hcoord j)
    have h3 := hsep i j hij
    have : (L : ℝ) < |((x i).2 : ℝ) - (x j).2| := by
      rcases abs_cases (τ i - τ j) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
        rcases abs_cases (((x i).2 : ℝ) - (x j).2) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> linarith
    exact_mod_cast this
  obtain ⟨_, ⟨r, hr, rfl⟩, hz⟩ := exists_inner_le_of_ball_subset hρ.le
    (hS (fun i => (x i).1) (fun i => (x i).2) c hm1 hm hwin' hsep') (expo x - τ)
  refine ⟨r, hr, ?_⟩
  set z := uvecA (fun i => (x i).1) (fun i => (x i).2) L r
  set e := expo x - τ
  have hzn : ‖z‖ ≤ m * L / 10 := norm_uvecA_le _ _ r hr
  have hzv : ‖z - (τ' - τ)‖ ≤ δ := (norm_sub_le _ _).trans (by linarith)
  have heq : expo (chunkList L ((L / 2 : ℕ) : ℤ) r x) - τ' = e + (z - (τ' - τ)) := by
    rw [expo_chunk L hL r x]; simp only [e, z]; abel
  rw [heq]
  have h1 := track_step hρ.le hz hv
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hsq : ‖z - (τ' - τ)‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzv 2
  have h2 : ‖e + (z - (τ' - τ))‖ ≤ ‖e‖ + δ := (norm_add_le _ _).trans (by linarith)
  by_cases hc : δ ^ 2 / ρ ≤ ‖e‖
  · have : δ ^ 2 ≤ ρ * ‖e‖ := by rwa [div_le_iff₀ hρ, mul_comm] at hc
    have h3 : ‖e + (z - (τ' - τ))‖ ^ 2 ≤ ‖e‖ ^ 2 := by linarith
    have := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (two_ne_zero)).mp h3
    linarith
  · push Not at hc; rw [hE]; linarith

/-- **Following a separated path** (Section 4.1): the whole path is followed with error at most `E`, every chunk
satisfying the count bounds. -/
theorem track {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 < ρ) (hL : Even L)
    {m : ℕ} (x0 : Fin m → Rec) (c : ℤ) (hm1 : 1 ≤ m) (hm : m ≤ w)
    (τ : ℕ → EuclideanSpace ℝ (Fin m)) (E δ : ℝ) (hδ : m * L / 10 + ρ / 4 ≤ δ) (hE : E = δ ^ 2 / ρ + δ)
    (h0 : ‖expo x0 - τ 0‖ ≤ E) (hv : ∀ n, ‖τ (n + 1) - τ n‖ ≤ ρ / 4)
    (hsep : ∀ n i j, i ≠ j → (L : ℝ) + 2 * E < |τ n i - τ n j|)
    (hwin : ∀ n i, (c : ℝ) + E ≤ τ n i ∧ τ n i ≤ c + (w ^ C : ℕ) - E) (N : ℕ) :
    ∃ x : ℕ → (Fin m → Rec), x 0 = x0 ∧
      (∀ n < N, ∃ r : Z2, PermittedA (fun i => (x n i).1) (fun i => (x n i).2) L r ∧
        x (n + 1) = chunkList L ((L / 2 : ℕ) : ℤ) r (x n)) ∧
      ∀ n ≤ N, ‖expo (x n) - τ n‖ ≤ E := by
  induction N with
  | zero => exact ⟨fun _ => x0, rfl, fun n hn => absurd hn (by omega), fun n hn => by
      rw [show n = 0 by omega]; exact h0⟩
  | succ N ih =>
    obtain ⟨x, hx0, hstep, hb⟩ := ih
    obtain ⟨r, hr, hnext⟩ := track_one hS hρ hL (x N) c hm1 hm (τ N) (τ (N + 1)) E δ hδ hE (hb N le_rfl) (hv N)
      (hsep N) (hwin N)
    refine ⟨fun n => if n ≤ N then x n else chunkList L ((L / 2 : ℕ) : ℤ) r (x N), by simp [hx0], ?_, ?_⟩
    · intro n hn
      by_cases h : n < N
      · obtain ⟨r', hr', he'⟩ := hstep n h
        refine ⟨r', by simpa [show n ≤ N by omega] using hr', ?_⟩
        simp [show n ≤ N by omega, show n + 1 ≤ N by omega, he']
      · have hnN : n = N := by omega
        subst hnN
        exact ⟨r, by simpa using hr, by simp⟩
    · intro n hn
      by_cases h : n ≤ N
      · simpa [h] using hb n h
      · have : n = N + 1 := by omega
        subst this
        simpa using hnext

end Collatz.Adic

/-!
# The additive terms `B_t` (Step 1 of Proposition 1)

`HistB x β`: the list comes from one history whose additive terms `B_i = G_i / 2^t` are all at most `β`.

* `histB_chunk`: any chunk of `k` steps: `β' + 1 ≤ (3/2)^k (β + 1)`; `histB_run` for a whole program.
* `histB_permitted`: a steering chunk (count bounds `u ≤ 0.6 L`, `L ≥ 25`) halves the bound up to `(3/2)^L`:
  `β' = β/2 + (3/2)^L`.  (The draft's multiplier is `(3^0.6/2)^L`; `1/2` is all that is needed.)
* `histB_hold`: `N` steering chunks give `β/2^N + 2 (3/2)^L`, so a long hold forgets the history.
* `histB_pair`: two records of the list with exponents `a`, `a + d` satisfy `Y = 3^d X + c`, `c ∈ ℤ`,
  `|c| ≤ (1 + 3^d) β`.
-/

namespace Collatz.Adic

open Finset

def HistB {m : ℕ} (x : Fin m → Rec) (β : ℝ) : Prop :=
  ∃ t : ℕ, ∃ G : Fin m → ℕ, Hist x t G ∧ ∀ i, (G i : ℝ) / 2 ^ t ≤ β

/-- Run a program on every record. -/
noncomputable def runList (P : List Chunk) {m : ℕ} (x : Fin m → Rec) : Fin m → Rec := fun i => runRec P (x i)

theorem runList_cons (ch : Chunk) (P : List Chunk) {m : ℕ} (x : Fin m → Rec) :
    runList (ch :: P) x = runList P (chunkList ch.1 ch.2.1 ch.2.2 x) := rfl

theorem runList_append (P Q : List Chunk) {m : ℕ} (x : Fin m → Rec) :
    runList (P ++ Q) x = runList Q (runList P x) := by
  funext i; simp [runList, runRec_append]

theorem histB_mono {m : ℕ} {x : Fin m → Rec} {β β' : ℝ} (h : HistB x β) (hb : β ≤ β') : HistB x β' := by
  obtain ⟨t, G, hH, hG⟩ := h; exact ⟨t, G, hH, fun i => (hG i).trans hb⟩

theorem histB_init {m : ℕ} (α : Fin m → ℤ) : HistB (fun i => ((0 : Z2), α i)) 0 :=
  ⟨0, fun _ => 0, hist_init α, fun i => by simp⟩

theorem histB_nonneg {m : ℕ} {x : Fin m → Rec} {β : ℝ} (h : HistB x β) (hm : 0 < m) : 0 ≤ β := by
  obtain ⟨t, G, _, hG⟩ := h
  exact le_trans (by positivity) (hG ⟨0, hm⟩)

/-- The per-chunk bound behind both cases. -/
theorem histB_chunk_aux {m : ℕ} {x : Fin m → Rec} {β : ℝ} (h : HistB x β) (k : ℕ) (s : ℤ) (r : Z2) (θ : ℝ)
    (hθ : ∀ i, (3 : ℝ) ^ un k ((x i).1 + p3 (x i).2 * r) / 2 ^ k ≤ θ) (_hβ : 0 ≤ β) :
    HistB (chunkList k s r x) (θ * β + (3 / 2) ^ k - 1) := by
  obtain ⟨t, G, hH, hG⟩ := h
  obtain ⟨G', hH', hb⟩ := hist_chunk hH k s r
  refine ⟨t + k, G', hH', fun i => ?_⟩
  have h1 := hb i
  set u := un k ((x i).1 + p3 (x i).2 * r)
  have h1' : (G' i : ℝ) + 2 ^ t * 2 ^ k ≤ 3 ^ u * G i + 2 ^ t * 3 ^ k := by exact_mod_cast h1
  have ht : (0 : ℝ) < 2 ^ t := by positivity
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have e : (G' i : ℝ) / 2 ^ (t + k) ≤ 3 ^ u / 2 ^ k * (G i / 2 ^ t) + (3 / 2) ^ k - 1 := by
    rw [pow_add, div_pow]
    rw [div_le_iff₀ (by positivity)]
    have : (3 : ℝ) ^ u / 2 ^ k * (G i / 2 ^ t) * (2 ^ t * 2 ^ k) = 3 ^ u * G i := by field_simp
    have h2 : ((3 : ℝ) ^ k / 2 ^ k - 1) * (2 ^ t * 2 ^ k) = 2 ^ t * 3 ^ k - 2 ^ t * 2 ^ k := by field_simp
    nlinarith
  have hθi := hθ i
  have hG0 : (0 : ℝ) ≤ G i / 2 ^ t := by positivity
  calc (G' i : ℝ) / 2 ^ (t + k) ≤ 3 ^ u / 2 ^ k * (G i / 2 ^ t) + (3 / 2) ^ k - 1 := e
    _ ≤ θ * β + (3 / 2) ^ k - 1 := by
        have := mul_le_mul hθi (hG i) hG0 (le_trans (by positivity) hθi)
        linarith

/-- Any chunk: `β' + 1 ≤ (3/2)^k (β + 1)`. -/
theorem histB_chunk {m : ℕ} {x : Fin m → Rec} {β : ℝ} (h : HistB x β) (hβ : 0 ≤ β) (k : ℕ) (s : ℤ) (r : Z2) :
    HistB (chunkList k s r x) ((3 / 2) ^ k * (β + 1) - 1) := by
  have := histB_chunk_aux h k s r ((3 / 2) ^ k) (fun i => by
    rw [div_pow]
    gcongr
    · norm_num
    · exact un_le k _) hβ
  exact histB_mono this (by ring_nf; rfl)

theorem histB_run : ∀ (P : List Chunk) {m : ℕ} {x : Fin m → Rec} {β : ℝ}, HistB x β → 0 ≤ β →
    HistB (runList P x) ((3 / 2) ^ len P * (β + 1) - 1) := by
  intro P
  induction P with
  | nil =>
    intro m x β h _
    have e : runList [] x = x := rfl
    rw [e]; simpa [len] using h
  | cons ch P ih =>
    intro m x β h hβ
    rw [runList_cons, len_cons]
    have h1 := histB_chunk h hβ ch.1 ch.2.1 ch.2.2
    have hβ1 : 0 ≤ (3 / 2 : ℝ) ^ ch.1 * (β + 1) - 1 := by
      have : (1 : ℝ) ≤ (3 / 2) ^ ch.1 := one_le_pow₀ (by norm_num)
      nlinarith
    have := ih h1 hβ1
    refine histB_mono this (le_of_eq ?_)
    rw [pow_add]; ring

theorem thirtytwo_le (L : ℕ) (hL : 25 ≤ L) : 32 * 27 ^ L ≤ 32 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L _ ih =>
    calc 32 * 27 ^ (L + 1) = 27 * (32 * 27 ^ L) := by ring
      _ ≤ 27 * 32 ^ L := Nat.mul_le_mul_left _ ih
      _ ≤ 32 * 32 ^ L := Nat.mul_le_mul_right _ (by norm_num)
      _ = 32 ^ (L + 1) := by ring

theorem two_mul_three_pow_le {L u : ℕ} (hL : 25 ≤ L) (hu : 5 * u ≤ 3 * L) : 2 * 3 ^ u ≤ 2 ^ L := by
  have h1 : (2 * 3 ^ u) ^ 5 ≤ (2 ^ L) ^ 5 := by
    calc (2 * 3 ^ u) ^ 5 = 32 * 3 ^ (5 * u) := by ring
      _ ≤ 32 * 3 ^ (3 * L) := by gcongr
      _ = 32 * 27 ^ L := by rw [pow_mul]; norm_num
      _ ≤ 32 ^ L := thirtytwo_le L hL
      _ = (2 ^ L) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1

/-- A steering chunk halves the bound up to `(3/2)^L`. -/
theorem histB_permitted {m : ℕ} {x : Fin m → Rec} {β : ℝ} (h : HistB x β) (hβ : 0 ≤ β) {L : ℕ} (hL : 25 ≤ L)
    (s : ℤ) (r : Z2) (hP : PermittedA (fun i => (x i).1) (fun i => (x i).2) L r) :
    HistB (chunkList L s r x) (β / 2 + (3 / 2) ^ L) := by
  have := histB_chunk_aux h L s r (1 / 2) (fun i => by
    obtain ⟨_, h2⟩ := hP i
    have hu : 5 * un L ((x i).1 + p3 (x i).2 * r) ≤ 3 * L := by
      have : (5 : ℝ) * un L ((x i).1 + p3 (x i).2 * r) ≤ 3 * L := by linarith
      exact_mod_cast this
    have h3 := two_mul_three_pow_le hL hu
    have h3' : (2 : ℝ) * 3 ^ un L ((x i).1 + p3 (x i).2 * r) ≤ 2 ^ L := by exact_mod_cast h3
    rw [div_le_iff₀ (by positivity)]; linarith) hβ
  exact histB_mono this (by linarith)

/-- **The hold.**  `N` steering chunks: `β/2^N + 2 (3/2)^L`. -/
theorem histB_hold {L : ℕ} (hL : 25 ≤ L) {m : ℕ} (x : ℕ → (Fin m → Rec)) (N : ℕ)
    (hstep : ∀ n < N, ∃ r : Z2, PermittedA (fun i => (x n i).1) (fun i => (x n i).2) L r ∧
      x (n + 1) = chunkList L ((L / 2 : ℕ) : ℤ) r (x n))
    {β : ℝ} (h0 : HistB (x 0) β) (hβ : 0 ≤ β) :
    HistB (x N) (β / 2 ^ N + 2 * (3 / 2) ^ L) := by
  induction N with
  | zero => exact histB_mono h0 (by simp; positivity)
  | succ N ih =>
    have hN := ih (fun n hn => hstep n (by omega))
    obtain ⟨r, hr, hx⟩ := hstep N (by omega)
    have hb0 : 0 ≤ β / 2 ^ N + 2 * (3 / 2 : ℝ) ^ L := by positivity
    have := histB_permitted hN hb0 hL ((L / 2 : ℕ) : ℤ) r hr
    rw [hx]
    refine histB_mono this (le_of_eq ?_)
    rw [pow_succ]; field_simp; ring

/-- Relation (5) with the size bound `|c| ≤ (1 + 3^d) β`. -/
theorem histB_pair {m : ℕ} {x : Fin m → Rec} {β : ℝ} (h : HistB x β) (i j : Fin m) (d : ℕ)
    (hd : (x j).2 = (x i).2 + d) :
    ∃ c : ℤ, (x j).1 = 3 ^ d * (x i).1 + c ∧ |(c : ℝ)| ≤ β + 3 ^ d * β := by
  obtain ⟨t, G, hH, hG⟩ := h
  obtain ⟨c, hc, h2⟩ := hist_pair hH i j d hd
  refine ⟨c, hc, (abs_pair_le h2).trans ?_⟩
  have := hG i; have := hG j
  have h3 : (0 : ℝ) ≤ 3 ^ d := by positivity
  nlinarith

end Collatz.Adic

/-!
# Steering phases: interpolate linearly, then hold (Steps 1 and 5 of Proposition 1)

`lpath τA τB N n` moves linearly from `τA` to `τB` in `N` chunks and then stays at `τB`.  Linear interpolation
keeps the order and the gaps of two increasing configurations, and stays in any window containing both.

`phase`: from a list whose exponents are within `E` of `τA`, a program of `N + N_h` steering chunks brings them
within `E` of `τB` (every chunk satisfies the count bounds), and the additive terms contract to
`β / 2^(N + N_h) + 2 (3/2)^L`.
-/

namespace Collatz.Adic

open Finset

abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)

noncomputable def lpath {m : ℕ} (τA τB : Vec m) (N : ℕ) (n : ℕ) : Vec m :=
  τA + (((min n N : ℕ) : ℝ) / N) • (τB - τA)

theorem lpath_apply {m : ℕ} (τA τB : Vec m) (N n : ℕ) (i : Fin m) :
    lpath τA τB N n i = τA i + (((min n N : ℕ) : ℝ) / N) * (τB i - τA i) := by
  simp [lpath]

theorem lpath_theta (N n : ℕ) (hN : 0 < N) :
    0 ≤ (((min n N : ℕ) : ℝ) / N) ∧ (((min n N : ℕ) : ℝ) / N) ≤ 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hN']; exact_mod_cast min_le_right n N

theorem lpath_end {m : ℕ} (τA τB : Vec m) (N n : ℕ) (hN : 0 < N) (hn : N ≤ n) : lpath τA τB N n = τB := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [lpath, min_eq_right hn, div_self hN']

theorem lpath_zero {m : ℕ} (τA τB : Vec m) (N : ℕ) : lpath τA τB N 0 = τA := by simp [lpath]

theorem lpath_step {m : ℕ} (τA τB : Vec m) (N n : ℕ) (hN : 0 < N) :
    ‖lpath τA τB N (n + 1) - lpath τA τB N n‖ ≤ ‖τB - τA‖ / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : lpath τA τB N (n + 1) - lpath τA τB N n =
      ((((min (n + 1) N : ℕ) : ℝ) - ((min n N : ℕ) : ℝ)) / N) • (τB - τA) := by
    simp only [lpath]; rw [sub_div, sub_smul]; abel
  rw [e, norm_smul, Real.norm_eq_abs, div_eq_mul_inv, div_eq_mul_inv, mul_comm (‖τB - τA‖)]
  gcongr
  rw [abs_mul, abs_of_pos (inv_pos.mpr hN')]
  have : |(((min (n + 1) N : ℕ) : ℝ) - ((min n N : ℕ) : ℝ))| ≤ 1 := by
    rcases lt_or_ge n N with h | h
    · rw [min_eq_left (by omega : n + 1 ≤ N), min_eq_left h.le]; push_cast; simp
    · rw [min_eq_right (by omega : N ≤ n + 1), min_eq_right h]; simp
  nlinarith [inv_pos.mpr hN']

theorem lpath_gap {m : ℕ} (τA τB : Vec m) (N n : ℕ) (hN : 0 < N) (i j : Fin m) (g : ℝ)
    (hA : g < τA j - τA i) (hB : g < τB j - τB i) : g < lpath τA τB N n j - lpath τA τB N n i := by
  rw [lpath_apply, lpath_apply]
  obtain ⟨h0, h1⟩ := lpath_theta N n hN
  set θ := (((min n N : ℕ) : ℝ) / N)
  set μ := min (τA j - τA i - g) (τB j - τB i - g)
  have hμ : 0 < μ := lt_min (by linarith) (by linarith)
  have k1 := mul_le_mul_of_nonneg_left (min_le_left (τA j - τA i - g) (τB j - τB i - g)) (sub_nonneg.2 h1)
  have k2 := mul_le_mul_of_nonneg_left (min_le_right (τA j - τA i - g) (τB j - τB i - g)) h0
  nlinarith

theorem lpath_win {m : ℕ} (τA τB : Vec m) (N n : ℕ) (hN : 0 < N) (i : Fin m) (lo hi : ℝ)
    (hA : lo ≤ τA i ∧ τA i ≤ hi) (hB : lo ≤ τB i ∧ τB i ≤ hi) :
    lo ≤ lpath τA τB N n i ∧ lpath τA τB N n i ≤ hi := by
  rw [lpath_apply]
  obtain ⟨h0, h1⟩ := lpath_theta N n hN
  set θ := (((min n N : ℕ) : ℝ) / N)
  constructor <;> nlinarith [hA.1, hA.2, hB.1, hB.2]

/-- A sequence of chunks is a program. -/
theorem seq_to_program {L : ℕ} {s : ℤ} {m : ℕ} : ∀ (N : ℕ) (x : ℕ → (Fin m → Rec)),
    (∀ n < N, ∃ r : Z2, x (n + 1) = chunkList L s r (x n)) →
    ∃ P : List Chunk, P.length = N ∧ (∀ ch ∈ P, ch.1 = L ∧ ch.2.1 = s) ∧ runList P (x 0) = x N := by
  intro N
  induction N with
  | zero => intro x _; exact ⟨[], rfl, by simp, rfl⟩
  | succ N ih =>
    intro x hx
    obtain ⟨r, hr⟩ := hx 0 (by omega)
    obtain ⟨P, hl, hP, hrun⟩ := ih (fun n => x (n + 1)) (fun n hn => hx (n + 1) (by omega))
    refine ⟨(L, s, r) :: P, by simp [hl], ?_, ?_⟩
    · intro ch hch
      rcases List.mem_cons.mp hch with rfl | h
      · simp
      · exact hP ch h
    · rw [runList_cons]; simp only at hrun ⊢; rw [← hr]; exact hrun

theorem len_const (L : ℕ) : ∀ (P : List Chunk), (∀ ch ∈ P, ch.1 = L) → len P = P.length * L := by
  intro P
  induction P with
  | nil => intro _; simp [len]
  | cons ch P ih =>
    intro h
    rw [len_cons, h ch (by simp), ih (fun c hc => h c (by simp [hc]))]
    simp; ring

/-- **A steering phase**: linear interpolation in `N` chunks, then a hold of `N_h` chunks. -/
theorem phase {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 < ρ) (hL : Even L) (hL25 : 25 ≤ L)
    {m : ℕ} (x0 : Fin m → Rec) (hm1 : 1 ≤ m) (hm : m ≤ w) (τA τB : Vec m) (N Nh : ℕ) (hN : 0 < N)
    (hspeed : 4 * ‖τB - τA‖ ≤ ρ * N) (E δ : ℝ) (hδ : m * L / 10 + ρ / 4 ≤ δ) (hE : E = δ ^ 2 / ρ + δ)
    (h0 : ‖expo x0 - τA‖ ≤ E)
    (hgapA : ∀ i j : Fin m, i < j → (L : ℝ) + 2 * E < τA j - τA i)
    (hgapB : ∀ i j : Fin m, i < j → (L : ℝ) + 2 * E < τB j - τB i)
    (hwinA : ∀ i, E ≤ τA i ∧ τA i ≤ (w ^ C : ℕ) - E) (hwinB : ∀ i, E ≤ τB i ∧ τB i ≤ (w ^ C : ℕ) - E)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : HistB x0 β) :
    ∃ P : List Chunk, P.length = N + Nh ∧ (∀ ch ∈ P, ch.1 = L ∧ ch.2.1 = ((L / 2 : ℕ) : ℤ)) ∧
      ‖expo (runList P x0) - τB‖ ≤ E ∧ HistB (runList P x0) (β / 2 ^ (N + Nh) + 2 * (3 / 2) ^ L) := by
  set τ := lpath τA τB N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hv : ∀ n, ‖τ (n + 1) - τ n‖ ≤ ρ / 4 := by
    intro n
    refine (lpath_step τA τB N n hN).trans ?_
    rw [div_le_iff₀ hN']; linarith
  have hsep : ∀ n (i j : Fin m), i ≠ j → (L : ℝ) + 2 * E < |τ n i - τ n j| := by
    intro n i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have := lpath_gap τA τB N n hN i j _ (hgapA i j h) (hgapB i j h)
      rw [abs_sub_comm]; exact this.trans_le (le_abs_self _)
    · have := lpath_gap τA τB N n hN j i _ (hgapA j i h) (hgapB j i h)
      exact this.trans_le (le_abs_self _)
  have hwin : ∀ n i, ((0 : ℤ) : ℝ) + E ≤ τ n i ∧ τ n i ≤ ((0 : ℤ) : ℝ) + (w ^ C : ℕ) - E := by
    intro n i
    have := lpath_win τA τB N n hN i E ((w ^ C : ℕ) - E) (hwinA i) (hwinB i)
    simpa using this
  obtain ⟨x, hx0, hstep, hb⟩ := track hS hρ hL x0 0 hm1 hm τ E δ hδ hE
    (by simpa [τ, lpath_zero] using h0) hv hsep hwin (N + Nh)
  have hB := histB_hold hL25 x (N + Nh) hstep (by rw [hx0]; exact hβ) hβ0
  obtain ⟨P, hl, hP, hrun⟩ := seq_to_program (L := L) (s := ((L / 2 : ℕ) : ℤ)) (N + Nh) x
    (fun n hn => by obtain ⟨r, _, h⟩ := hstep n hn; exact ⟨r, h⟩)
  rw [hx0] at hrun
  refine ⟨P, hl, hP, ?_, ?_⟩
  · rw [hrun]
    have := hb (N + Nh) le_rfl
    rwa [show τ (N + Nh) = τB from lpath_end τA τB N _ hN (by omega)] at this
  · rw [hrun]; exact hB

end Collatz.Adic
