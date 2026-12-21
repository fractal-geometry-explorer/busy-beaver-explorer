import CollatzLHard.RecordList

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
