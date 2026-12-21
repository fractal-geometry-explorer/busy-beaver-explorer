import CollatzLHard.Phase

/-!
# Step 2 of Proposition 1: normalize, switch, launch

* `runRec_expo`: a program moves an exponent by between `−Σ s` and `len − Σ s`.
* `switch_rec`: the switch as an identity of records.  For `b + 3^a H`, `b + 1 + 3^a H` there are `r₀` and `Z` such
  that the residue `r₀` sends them to `Z + 1`, `Z` and `r₁ = r₀ + 3^(−a)` sends them to `Z`, `Z + 1` (exponent `a`).
* `step2`: from two labels `lo`, `hi` of one history with exponent gap `d > 0`: Lemma 2 normalizes them (at most
  `200 (1 + d + log₂(2 + |c|))²` one-step chunks, `|c| ≤ (1 + 3^d) β`), the switch realizes both settings, and a
  common launch (at most `2R'` one-step chunks) separates the active records to gap `R'` with `hi` on top.  The active
  records of the two settings agree after relabelling by the transposition.
-/

namespace Collatz.Adic

def ssum (P : List Chunk) : ℤ := (P.map (fun ch => ch.2.1)).sum

theorem ssum_cons (ch : Chunk) (P : List Chunk) : ssum (ch :: P) = ch.2.1 + ssum P := by simp [ssum]

theorem ssum_append (P Q : List Chunk) : ssum (P ++ Q) = ssum P + ssum Q := by simp [ssum]

theorem chunkRec_expo (k : ℕ) (s : ℤ) (r : Z2) (x : Rec) :
    x.2 - s ≤ (chunkRec k s r x).2 ∧ (chunkRec k s r x).2 ≤ x.2 + k - s := by
  simp only [chunkRec]
  have := un_le k (x.1 + p3 x.2 * r)
  constructor <;> omega

theorem runRec_expo : ∀ (P : List Chunk) (x : Rec),
    x.2 - ssum P ≤ (runRec P x).2 ∧ (runRec P x).2 ≤ x.2 + len P - ssum P := by
  intro P
  induction P with
  | nil => intro x; simp [runRec, ssum, len]
  | cons ch P ih =>
    intro x
    obtain ⟨h1, h2⟩ := ih (chunkRec ch.1 ch.2.1 ch.2.2 x)
    obtain ⟨h3, h4⟩ := chunkRec_expo ch.1 ch.2.1 ch.2.2 x
    simp only [runRec, ssum_cons, len_cons]
    push_cast
    constructor <;> omega

theorem runRec_expo_diff (P : List Chunk) (x y : Rec) :
    |((runRec P y).2 - (runRec P x).2) - (y.2 - x.2)| ≤ len P := by
  obtain ⟨h1, h2⟩ := runRec_expo P x
  obtain ⟨h3, h4⟩ := runRec_expo P y
  rw [abs_le]; constructor <;> omega

theorem ssum_of_unit : ∀ (P : List Chunk), (∀ ch ∈ P, ch.1 = 1 ∧ ch.2.1 = 0) → ssum P = 0 := by
  intro P
  induction P with
  | nil => intro _; rfl
  | cons ch P ih =>
    intro h
    rw [ssum_cons, (h ch (by simp)).2, ih (fun c hc => h c (by simp [hc]))]; simp

/-- The switch as an identity of records. -/
theorem switch_rec (b : Z2) (a : ℤ) : ∃ r0 Z : Z2,
    chunkRec 7 3 r0 (b, a) = (Z + 1, a) ∧ chunkRec 7 3 r0 (b + 1, a) = (Z, a) ∧
    chunkRec 7 3 (r0 + p3 (-a)) (b, a) = (Z, a) ∧ chunkRec 7 3 (r0 + p3 (-a)) (b + 1, a) = (Z + 1, a) := by
  obtain ⟨r0, _, q, _, hsw⟩ := switch b a
  refine ⟨r0, 16 + 27 * q, ?_, ?_, ?_, ?_⟩ <;> apply rec_eq_of_value <;> intro H <;>
    rw [← chunkRec_value] <;> simp only
  · rw [(hsw H).1.1]; ring
  · rw [(hsw H).1.2]
  · rw [(hsw H).2.1]
  · rw [(hsw H).2.2]; ring

theorem runList_apply (P : List Chunk) {m : ℕ} (x : Fin m → Rec) (i : Fin m) : runList P x i = runRec P (x i) := rfl

/-- **Step 2.** -/
theorem step2 {m : ℕ} (x1 : Fin m → Rec) (lo hi : Fin m) (d : ℕ) (hd0 : 0 < d)
    (hd : (x1 hi).2 = (x1 lo).2 + d) {β : ℝ} (hβ : HistB x1 β) (R' : ℕ) :
    ∃ (c : ℤ) (P2 : List Chunk) (r0 : Z2) (a : ℤ) (Pl : List Chunk),
      |(c : ℝ)| ≤ β + 3 ^ d * β ∧
      P2.length ≤ 200 * (1 + d + Nat.log 2 (2 + c.natAbs)) ^ 2 ∧ len P2 = P2.length ∧ ssum P2 = 0 ∧
      Pl.length ≤ 2 * R' ∧ len Pl = Pl.length ∧ ssum Pl = 0 ∧
      (runList P2 x1 lo).2 = a ∧ (runList P2 x1 hi).2 = a ∧
      runList ((7, 3, r0) :: Pl) (runList P2 x1) lo = runList ((7, 3, r0 + p3 (-a)) :: Pl) (runList P2 x1) hi ∧
      runList ((7, 3, r0) :: Pl) (runList P2 x1) hi = runList ((7, 3, r0 + p3 (-a)) :: Pl) (runList P2 x1) lo ∧
      (runList ((7, 3, r0) :: Pl) (runList P2 x1) hi).2 =
        (runList ((7, 3, r0) :: Pl) (runList P2 x1) lo).2 + R' := by
  obtain ⟨c, hc, hcb⟩ := histB_pair hβ lo hi d hd
  have hne : (d, c) ≠ (0, 0) := by intro h; simp at h; omega
  obtain ⟨k, hk, s, hreach⟩ := L2.lemma2_equal d c hne
  obtain ⟨P2, hl2, hlen2, hP2, hrel⟩ := pair_program hreach (x1 lo) (x1 hi) hd hc
  have hs2 : ssum P2 = 0 := ssum_of_unit P2 hP2
  simp only [runList_apply]
  cases s
  · -- label `lo` holds `b`, label `hi` holds `b + 1`
    simp only [Bool.false_eq_true, ite_false, Nat.cast_zero, add_zero, pow_zero, one_mul] at hrel
    obtain ⟨he, hb⟩ := hrel
    set X := runRec P2 (x1 lo)
    set Y := runRec P2 (x1 hi)
    obtain ⟨r0, Z, s1, s2, s3, s4⟩ := switch_rec X.1 X.2
    have hY : runRec P2 (x1 hi) = (X.1 + 1, X.2) := Prod.ext (by rw [hb]; ring) he
    have hX0 : runRec P2 (x1 lo) = (X.1, X.2) := rfl
    obtain ⟨k', hk', e, _, hreach'⟩ := L2.lemma2_launch R' true
    obtain ⟨Pl, hll, hlenl, hPl, hrel'⟩ := pair_program hreach' (Z, X.2) (Z + 1, X.2) (by simp) (by simp)
    simp only [ite_true] at hrel'
    refine ⟨c, P2, r0, X.2, Pl, hcb, by omega, by rw [hlen2, hl2], hs2, by omega, by rw [hlenl, hll],
      ssum_of_unit Pl hPl, rfl, by rw [he], ?_, ?_, ?_⟩
    · simp only [runRec]; rw [hY, hX0, s1, s4]
    · simp only [runRec]; rw [hY, hX0, s2, s3]
    · simp only [runRec]; rw [hY, hX0, s1, s2]; exact hrel'.1
  · -- label `hi` holds `b`, label `lo` holds `b + 1`
    simp only [ite_true, Nat.cast_zero, add_zero, pow_zero, one_mul] at hrel
    obtain ⟨he, hb⟩ := hrel
    set X := runRec P2 (x1 lo)
    set Y := runRec P2 (x1 hi)
    obtain ⟨r0, Z, s1, s2, s3, s4⟩ := switch_rec Y.1 Y.2
    have hX : runRec P2 (x1 lo) = (Y.1 + 1, Y.2) := Prod.ext (by rw [hb]; ring) he
    have hY0 : runRec P2 (x1 hi) = (Y.1, Y.2) := rfl
    obtain ⟨k', hk', e, _, hreach'⟩ := L2.lemma2_launch R' false
    obtain ⟨Pl, hll, hlenl, hPl, hrel'⟩ := pair_program hreach' (Z, Y.2) (Z + 1, Y.2) (by simp) (by simp)
    simp only [Bool.false_eq_true, ite_false] at hrel'
    refine ⟨c, P2, r0, Y.2, Pl, hcb, by omega, by rw [hlen2, hl2], hs2, by omega, by rw [hlenl, hll],
      ssum_of_unit Pl hPl, by rw [he], rfl, ?_, ?_, ?_⟩
    · simp only [runRec]; rw [hX, hY0, s2, s3]
    · simp only [runRec]; rw [hX, hY0, s1, s4]
    · simp only [runRec]; rw [hX, hY0, s1, s2]; exact hrel'.1

end Collatz.Adic
