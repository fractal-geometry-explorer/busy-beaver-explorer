import CollatzLHard.Steering
import CollatzLHard.Terras
import CollatzLHard.Assembly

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

/-!
# Step 3 of Proposition 1: amplify the active gap without separating the spectator copies

Two lists `u`, `v` (the two settings, relabelled so that the active records agree) receive common steering chunks.
`Vfun = ‖e‖² + Σ_i h_i²`, where `e` is the active tracking error and `h_i = d_i − proj_[−W, W](d_i)` for the
signed exponent difference `d_i` of spectator `i`'s two copies.

* `steer_family`: Lemma 1 for any finite family of records, with an arbitrary linear functional.
* `amp_one`: **the V-recursion.**  Steering on the two active records and both copies of each spectator with
  `h_i ≠ 0` (separated by more than `W ≥ L`), with the functional `(e, (−h_i, h_i))`, gives
  `V' ≤ V − ρ √V + K`, `K = 2(L/10 + ρ/8)² + m L²`; hence `V ≤ (K/ρ)² + K` persists.
* `amp`: iterate along symmetric targets for the active pair.
-/

namespace Collatz.Adic

open Finset

/-- Lemma 1 for a finite family of records and any functional `λ`. -/
theorem steer_family {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 ≤ ρ) {ι : Type*} [Fintype ι]
    (f : ι → Rec) (c : ℤ) (h1 : 1 ≤ Fintype.card ι) (hw : Fintype.card ι ≤ w)
    (hwin : ∀ k, c ≤ (f k).2 ∧ (f k).2 ≤ c + (w ^ C : ℕ))
    (hsep : ∀ k k', k ≠ k' → (L : ℤ) < |(f k).2 - (f k').2|) (l : ι → ℝ) :
    ∃ H : Z2, (∀ k, (2 / 5 : ℝ) * L ≤ un L ((f k).1 + p3 (f k).2 * H) ∧
        (un L ((f k).1 + p3 (f k).2 * H) : ℝ) ≤ 3 / 5 * L) ∧
      ∑ k, l k * ((un L ((f k).1 + p3 (f k).2 * H) : ℝ) - L / 2) ≤ -(ρ * Real.sqrt (∑ k, l k ^ 2)) := by
  set σ := (Fintype.equivFin ι).symm
  have hsepσ : ∀ i j : Fin (Fintype.card ι), i ≠ j → (L : ℤ) < |(f (σ i)).2 - (f (σ j)).2| :=
    fun i j hij => hsep _ _ (fun h => hij (σ.injective h))
  set e : EuclideanSpace ℝ (Fin (Fintype.card ι)) := (WithLp.equiv 2 _).symm (fun i => l (σ i))
  obtain ⟨_, ⟨H, hH, rfl⟩, hz⟩ := exists_inner_le_of_ball_subset hρ
    (hS (fun i => (f (σ i)).1) (fun i => (f (σ i)).2) c h1 hw (fun i => hwin _) hsepσ) e
  refine ⟨H, fun k => ?_, ?_⟩
  · have := hH (σ.symm k); simpa using this
  · have hin : inner ℝ e (uvecA (fun i => (f (σ i)).1) (fun i => (f (σ i)).2) L H) =
        ∑ k, l k * ((un L ((f k).1 + p3 (f k).2 * H) : ℝ) - L / 2) := by
      simp only [e, uvecA, PiLp.inner_apply, WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial]
      rw [← Equiv.sum_comp σ]
      refine sum_congr rfl fun i _ => by ring
    have hn : ‖e‖ = Real.sqrt (∑ k, l k ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      rw [← Equiv.sum_comp σ]
      refine sum_congr rfl fun i _ => ?_
      simp [e, Real.norm_eq_abs, sq_abs]
    rw [← hin, ← hn]; exact hz

/-! ## The V-function -/

/-- Signed distance from `d` to the interval `[−W, W]`. -/
noncomputable def hd (W d : ℝ) : ℝ := d - max (-W) (min W d)

theorem hd_eq_zero {W d : ℝ} (h : |d| ≤ W) : hd W d = 0 := by
  have := abs_le.mp h
  simp only [hd, min_eq_right this.2, max_eq_right this.1, sub_self]

theorem lt_abs_of_hd_ne_zero {W d : ℝ} (h : hd W d ≠ 0) : W < |d| := by
  by_contra h'; push Not at h'; exact h (hd_eq_zero h')

theorem abs_le_of_hd {W d : ℝ} (hW : 0 ≤ W) : |d| ≤ W + |hd W d| := by
  have h1 : -W ≤ max (-W) (min W d) := le_max_left _ _
  have h2 : max (-W) (min W d) ≤ W := max_le (by linarith) (min_le_left _ _)
  have e : d = max (-W) (min W d) + hd W d := by unfold hd; ring
  calc |d| = |max (-W) (min W d) + hd W d| := by rw [← e]
    _ ≤ |max (-W) (min W d)| + |hd W d| := abs_add_le _ _
    _ ≤ W + |hd W d| := by gcongr; exact abs_le.mpr ⟨h1, h2⟩

/-- The centred odd count of a record over an `L`-chunk with residue `H`. -/
noncomputable def zz (L : ℕ) (H : Z2) (x : Rec) : ℝ := (un L (x.1 + p3 x.2 * H) : ℝ) - L / 2

theorem expo_chunkRec {L : ℕ} (hL : Even L) (H : Z2) (x : Rec) :
    ((chunkRec L ((L / 2 : ℕ) : ℤ) H x).2 : ℝ) = x.2 + zz L H x := by
  obtain ⟨j, rfl⟩ := hL
  simp only [chunkRec, zz]
  rw [show (j + j) / 2 = j by omega]
  push_cast; ring

theorem abs_zz_le (L : ℕ) (H : Z2) (x : Rec) : |zz L H x| ≤ L / 2 := by
  unfold zz
  have := un_le L (x.1 + p3 x.2 * H)
  have h : (un L (x.1 + p3 x.2 * H) : ℝ) ≤ L := by exact_mod_cast this
  rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ un L (x.1 + p3 x.2 * H))]

noncomputable def dd {m : ℕ} (u v : Fin m → Rec) (i : Fin m) : ℝ := ((v i).2 : ℝ) - (u i).2

noncomputable def Vfun {m : ℕ} (u v : Fin m → Rec) (lo hi : Fin m) (τlo τhi W : ℝ) : ℝ :=
  (((u lo).2 : ℝ) - τlo) ^ 2 + (((u hi).2 : ℝ) - τhi) ^ 2 + ∑ i, hd W (dd u v i) ^ 2

theorem sq_le_Vfun_lo {m : ℕ} (u v : Fin m → Rec) (lo hi : Fin m) (τlo τhi W : ℝ) :
    (((u lo).2 : ℝ) - τlo) ^ 2 ≤ Vfun u v lo hi τlo τhi W := by
  unfold Vfun; have := sum_nonneg (fun i (_ : i ∈ univ) => sq_nonneg (hd W (dd u v i))); nlinarith [sq_nonneg (((u hi).2 : ℝ) - τhi)]

theorem sq_le_Vfun_hi {m : ℕ} (u v : Fin m → Rec) (lo hi : Fin m) (τlo τhi W : ℝ) :
    (((u hi).2 : ℝ) - τhi) ^ 2 ≤ Vfun u v lo hi τlo τhi W := by
  unfold Vfun; have := sum_nonneg (fun i (_ : i ∈ univ) => sq_nonneg (hd W (dd u v i))); nlinarith [sq_nonneg (((u lo).2 : ℝ) - τlo)]

theorem sq_le_Vfun_h {m : ℕ} (u v : Fin m → Rec) (lo hi : Fin m) (τlo τhi W : ℝ) (i : Fin m) :
    hd W (dd u v i) ^ 2 ≤ Vfun u v lo hi τlo τhi W := by
  unfold Vfun
  have := single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (hd W (dd u v j))) (mem_univ i)
  nlinarith [sq_nonneg (((u lo).2 : ℝ) - τlo), sq_nonneg (((u hi).2 : ℝ) - τhi)]

theorem Vfun_nonneg {m : ℕ} (u v : Fin m → Rec) (lo hi : Fin m) (τlo τhi W : ℝ) :
    0 ≤ Vfun u v lo hi τlo τhi W := le_trans (sq_nonneg _) (sq_le_Vfun_lo u v lo hi τlo τhi W)

/-- Sums over a selected subfamily of `Fin m × Bool`. -/
theorem sum_sel {m : ℕ} (p : Fin m × Bool → Prop) [DecidablePred p] (φ : Fin m × Bool → ℝ) :
    ∑ k : {k // p k}, φ k.1 = ∑ i, ((if p (i, false) then φ (i, false) else 0) +
      (if p (i, true) then φ (i, true) else 0)) := by
  rw [← Finset.sum_subtype (univ.filter p) (by simp), sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]; ring

/-- **The V-recursion**: one common steering chunk keeps `V ≤ (K/ρ)² + K`. -/
theorem amp_one {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 < ρ) (hL : Even L)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ w) (u v : Fin m → Rec) (lo hi : Fin m) (hlh : lo ≠ hi)
    (hvlo : v lo = u lo) (hvhi : v hi = u hi)
    (τlo τhi τlo' τhi' : ℝ) (hw1 : |τlo' - τlo| ≤ ρ / 8) (hw2 : |τhi' - τhi| ≤ ρ / 8)
    (W : ℝ) (hW : (L : ℝ) ≤ W) (K Vm : ℝ) (hK : 2 * (L / 10 + ρ / 8) ^ 2 + m * L ^ 2 ≤ K)
    (hVm : Vm = (K / ρ) ^ 2 + K) (hV : Vfun u v lo hi τlo τhi W ≤ Vm)
    (hact : (L : ℝ) + 2 * Real.sqrt Vm < τhi - τlo)
    (c : ℤ) (g : Fin m → ℝ) (ρg : ℝ)
    (hg : ∀ i, |((u i).2 : ℝ) - g i| ≤ ρg ∧ |((v i).2 : ℝ) - g i| ≤ ρg)
    (hgsep : ∀ i i', i ≠ i' → ¬ ((i = lo ∧ i' = hi) ∨ (i = hi ∧ i' = lo)) → 2 * ρg + L < |g i - g i'|)
    (hwin : ∀ i, (c : ℝ) + ρg ≤ g i ∧ g i ≤ c + (w ^ C : ℕ) - ρg) :
    ∃ H : Z2, Vfun (chunkList L ((L / 2 : ℕ) : ℤ) H u) (chunkList L ((L / 2 : ℕ) : ℤ) H v) lo hi τlo' τhi' W
      ≤ Vm := by
  classical
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hW0 : 0 ≤ W := hL0.trans hW
  set V := Vfun u v lo hi τlo τhi W with hVdef
  set elo := ((u lo).2 : ℝ) - τlo
  set ehi := ((u hi).2 : ℝ) - τhi
  set h : Fin m → ℝ := fun i => hd W (dd u v i) with hh
  have hlo0 : h lo = 0 := by simp only [hh, dd, hvlo, sub_self]; exact hd_eq_zero (by simpa using hW0)
  have hhi0 : h hi = 0 := by simp only [hh, dd, hvhi, sub_self]; exact hd_eq_zero (by simpa using hW0)
  have hV0 : 0 ≤ V := Vfun_nonneg u v lo hi τlo τhi W
  have helo : |elo| ≤ Real.sqrt V := Real.abs_le_sqrt (sq_le_Vfun_lo u v lo hi τlo τhi W)
  have hehi : |ehi| ≤ Real.sqrt V := Real.abs_le_sqrt (sq_le_Vfun_hi u v lo hi τlo τhi W)
  have hsV : Real.sqrt V ≤ Real.sqrt Vm := Real.sqrt_le_sqrt hV
  -- the selected family
  let p : Fin m × Bool → Prop := fun k =>
    (k.1 = lo ∧ k.2 = false) ∨ (k.1 = hi ∧ k.2 = false) ∨ (k.1 ≠ lo ∧ k.1 ≠ hi ∧ h k.1 ≠ 0)
  let F : Fin m × Bool → Rec := fun k => if k.2 then v k.1 else u k.1
  let lf : Fin m × Bool → ℝ := fun k =>
    if k.1 = lo then elo else if k.1 = hi then ehi else if k.2 then h k.1 else -h k.1
  have hpos : ∀ k : Fin m × Bool, |((F k).2 : ℝ) - g k.1| ≤ ρg := by
    intro k; simp only [F]; split_ifs; exacts [(hg k.1).2, (hg k.1).1]
  have hcard1 : 1 ≤ Fintype.card {k // p k} :=
    Fintype.card_pos_iff.mpr ⟨⟨(lo, false), Or.inl ⟨rfl, rfl⟩⟩⟩
  have hcardw : Fintype.card {k // p k} ≤ w := by
    refine (Fintype.card_subtype_le p).trans ?_
    simp [Fintype.card_prod]; omega
  have hwinF : ∀ k : {k // p k}, c ≤ (F k.1).2 ∧ (F k.1).2 ≤ c + (w ^ C : ℕ) := by
    intro k
    have h1 := abs_le.mp (hpos k.1)
    have h2 := hwin k.1.1
    constructor
    · have : (c : ℝ) ≤ (F k.1).2 := by linarith
      exact_mod_cast this
    · have : ((F k.1).2 : ℝ) ≤ c + (w ^ C : ℕ) := by linarith
      exact_mod_cast this
  have hsepF : ∀ k k' : {k // p k}, k ≠ k' → (L : ℤ) < |(F k.1).2 - (F k'.1).2| := by
    intro k k' hkk
    suffices hR : (L : ℝ) < |((F k.1).2 : ℝ) - (F k'.1).2| by exact_mod_cast hR
    obtain ⟨⟨i, b⟩, hk⟩ := k
    obtain ⟨⟨i', b'⟩, hk'⟩ := k'
    simp only at hk hk' ⊢
    have key0 : ∀ ii bb, p (ii, bb) → (ii = lo ∨ ii = hi) → bb = false := by
      intro ii bb hp hor
      simp only [p] at hp
      rcases hp with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h1, h2, _⟩
      · exact h1
      · exact h1
      · rcases hor with h | h
        · exact absurd h h1
        · exact absurd h h2
    by_cases hii : i = i'
    · subst hii
      have hbb : b ≠ b' := by intro hb; subst hb; exact hkk rfl
      -- the two copies of a selected spectator
      have hsp : i ≠ lo ∧ i ≠ hi ∧ h i ≠ 0 := by
        by_cases hl : i = lo ∨ i = hi
        · exact absurd ((key0 i b hk hl).trans (key0 i b' hk' hl).symm) hbb
        · push Not at hl
          simp only [p] at hk
          rcases hk with ⟨h1, _⟩ | ⟨h1, _⟩ | h3
          · exact absurd h1 hl.1
          · exact absurd h1 hl.2
          · exact h3
      have hW' := lt_abs_of_hd_ne_zero hsp.2.2
      simp only [dd] at hW'
      cases b <;> cases b'
      · exact absurd rfl hbb
      · show (L : ℝ) < |((u i).2 : ℝ) - (v i).2|
        rw [abs_sub_comm]; linarith
      · show (L : ℝ) < |((v i).2 : ℝ) - (u i).2|
        linarith
      · exact absurd rfl hbb
    · by_cases hact' : (i = lo ∧ i' = hi) ∨ (i = hi ∧ i' = lo)
      · -- the two active records
        have hb : b = false ∧ b' = false := by
          rcases hact' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨key0 i b hk (Or.inl h1), key0 i' b' hk' (Or.inr h2)⟩
          · exact ⟨key0 i b hk (Or.inr h1), key0 i' b' hk' (Or.inl h2)⟩
        obtain ⟨rfl, rfl⟩ := hb
        simp only [F, Bool.false_eq_true, ite_false]
        have hgap : (L : ℝ) < ((u hi).2 : ℝ) - (u lo).2 := by
          have := abs_le.mp helo; have := abs_le.mp hehi; linarith
        rcases hact' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [abs_sub_comm]; exact hgap.trans_le (le_abs_self _)
        · exact hgap.trans_le (le_abs_self _)
      · have := hgsep i i' hii hact'
        have h1 := abs_le.mp (hpos (i, b))
        have h2 := abs_le.mp (hpos (i', b'))
        rcases abs_cases (g i - g i') with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
          rcases abs_cases (((F (i, b)).2 : ℝ) - (F (i', b')).2) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
          simp only at h1 h2 <;> linarith
  obtain ⟨H, hperm, hsteer⟩ := steer_family hS hρ.le (fun k : {k // p k} => F k.1) c hcard1 hcardw hwinF
    hsepF (fun k => lf k.1)
  refine ⟨H, ?_⟩
  -- the increments
  set z : Rec → ℝ := zz L H
  have hzF : ∀ k : {k // p k}, ((un L ((F k.1).1 + p3 (F k.1).2 * H) : ℝ) - L / 2) = z (F k.1) := fun k => rfl
  simp only [hzF] at hsteer
  -- the functional and its norm
  have hFsum : ∑ k : {k // p k}, lf k.1 * z (F k.1) = elo * z (u lo) + ehi * z (u hi) +
      ∑ i, h i * (z (v i) - z (u i)) := by
    rw [sum_sel p (fun k => lf k * z (F k))]
    have e1 : elo * z (u lo) + ehi * z (u hi) + ∑ i, h i * (z (v i) - z (u i)) =
        ∑ i, ((if i = lo then elo * z (u lo) else 0) + (if i = hi then ehi * z (u hi) else 0) +
          h i * (z (v i) - z (u i))) := by
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp
    rw [e1]
    refine sum_congr rfl fun i _ => ?_
    by_cases hilo : i = lo
    · subst hilo; simp [p, lf, F, hlh, hlo0]
    · by_cases hihi : i = hi
      · subst hihi; simp [p, lf, F, hilo, hhi0]
      · by_cases hi0 : h i = 0
        · simp [p, lf, F, hilo, hihi, hi0]
        · simp [p, lf, F, hilo, hihi, hi0]; ring
  have hlsq : V ≤ ∑ k : {k // p k}, lf k.1 ^ 2 := by
    rw [sum_sel p (fun k => lf k ^ 2)]
    have e1 : V = ∑ i, ((if i = lo then elo ^ 2 else 0) + (if i = hi then ehi ^ 2 else 0) + h i ^ 2) := by
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
      simp only [mem_univ, ite_true]
      rw [hVdef]; rfl
    rw [e1]
    refine sum_le_sum fun i _ => ?_
    by_cases hilo : i = lo
    · subst hilo; simp [p, lf, hlh, hlo0]
    · by_cases hihi : i = hi
      · subst hihi; simp [p, lf, hilo, hhi0]
      · by_cases hi0 : h i = 0
        · simp [p, lf, hilo, hihi, hi0]
        · simp [p, lf, hilo, hihi, hi0]; nlinarith [sq_nonneg (h i)]
  have hFle : elo * z (u lo) + ehi * z (u hi) + ∑ i, h i * (z (v i) - z (u i)) ≤ -(ρ * Real.sqrt V) := by
    rw [← hFsum]
    refine hsteer.trans ?_
    have := Real.sqrt_le_sqrt hlsq
    nlinarith
  -- the new V
  set u' := chunkList L ((L / 2 : ℕ) : ℤ) H u
  set v' := chunkList L ((L / 2 : ℕ) : ℤ) H v
  have hu' : ∀ i, ((u' i).2 : ℝ) = (u i).2 + z (u i) := fun i => expo_chunkRec hL H (u i)
  have hv' : ∀ i, ((v' i).2 : ℝ) = (v i).2 + z (v i) := fun i => expo_chunkRec hL H (v i)
  have hdd : ∀ i, dd u' v' i = dd u v i + (z (v i) - z (u i)) := by
    intro i; simp only [dd, hu', hv']; ring
  have hhd : ∀ i, hd W (dd u' v' i) ^ 2 ≤ (h i + (z (v i) - z (u i))) ^ 2 := by
    intro i; rw [hdd]; exact interval_dist_sq_le (by linarith)
  set wlo := τlo' - τlo
  set whi := τhi' - τhi
  have hpermlo : |z (u lo)| ≤ L / 10 := by
    have := hperm ⟨(lo, false), Or.inl ⟨rfl, rfl⟩⟩
    simp only [F, Bool.false_eq_true, ite_false] at this
    simp only [z, zz]; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hpermhi : |z (u hi)| ≤ L / 10 := by
    have := hperm ⟨(hi, false), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    simp only [F, Bool.false_eq_true, ite_false] at this
    simp only [z, zz]; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hQ : (z (u lo) - wlo) ^ 2 + (z (u hi) - whi) ^ 2 + ∑ i, (z (v i) - z (u i)) ^ 2 ≤ K := by
    have q1 : (z (u lo) - wlo) ^ 2 ≤ (L / 10 + ρ / 8) ^ 2 := by
      have : |z (u lo) - wlo| ≤ L / 10 + ρ / 8 := (abs_sub _ _).trans (add_le_add hpermlo hw1)
      exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
    have q2 : (z (u hi) - whi) ^ 2 ≤ (L / 10 + ρ / 8) ^ 2 := by
      have : |z (u hi) - whi| ≤ L / 10 + ρ / 8 := (abs_sub _ _).trans (add_le_add hpermhi hw2)
      exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
    have q3 : ∑ i, (z (v i) - z (u i)) ^ 2 ≤ m * L ^ 2 := by
      calc ∑ i, (z (v i) - z (u i)) ^ 2 ≤ ∑ _i : Fin m, (L : ℝ) ^ 2 := by
            refine sum_le_sum fun i _ => ?_
            have : |z (v i) - z (u i)| ≤ L := by
              have := (abs_sub (z (v i)) (z (u i))).trans
                (add_le_add (abs_zz_le L H (v i)) (abs_zz_le L H (u i)))
              linarith
            exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
        _ = m * L ^ 2 := by simp
    linarith
  have hV' : Vfun u' v' lo hi τlo' τhi' W ≤ V - ρ * Real.sqrt V + K := by
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => hhd i
    have hexp : ∑ i, (h i + (z (v i) - z (u i))) ^ 2 =
        ∑ i, h i ^ 2 + 2 * ∑ i, h i * (z (v i) - z (u i)) + ∑ i, (z (v i) - z (u i)) ^ 2 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; refine sum_congr rfl fun i _ => by ring
    have hVe : V = elo ^ 2 + ehi ^ 2 + ∑ i, h i ^ 2 := by rw [hVdef]; rfl
    have hlo' : ((u' lo).2 : ℝ) - τlo' = elo + (z (u lo) - wlo) := by rw [hu']; ring
    have hhi' : ((u' hi).2 : ℝ) - τhi' = ehi + (z (u hi) - whi) := by rw [hu']; ring
    have hew : -(2 * (elo * wlo + ehi * whi)) ≤ ρ * Real.sqrt V / 2 := by
      have a1 : |elo * wlo| ≤ Real.sqrt V * (ρ / 8) := by
        rw [abs_mul]; exact mul_le_mul helo hw1 (abs_nonneg _) (Real.sqrt_nonneg _)
      have a2 : |ehi * whi| ≤ Real.sqrt V * (ρ / 8) := by
        rw [abs_mul]; exact mul_le_mul hehi hw2 (abs_nonneg _) (Real.sqrt_nonneg _)
      have := neg_abs_le (elo * wlo); have := neg_abs_le (ehi * whi)
      nlinarith
    have hρV : 0 ≤ ρ * Real.sqrt V := mul_nonneg hρ.le (Real.sqrt_nonneg _)
    have E1 : (elo + (z (u lo) - wlo)) ^ 2 = elo ^ 2 + 2 * (elo * z (u lo)) - 2 * (elo * wlo) +
        (z (u lo) - wlo) ^ 2 := by ring
    have E2 : (ehi + (z (u hi) - whi)) ^ 2 = ehi ^ 2 + 2 * (ehi * z (u hi)) - 2 * (ehi * whi) +
        (z (u hi) - whi) ^ 2 := by ring
    have hVf : Vfun u' v' lo hi τlo' τhi' W = (elo + (z (u lo) - wlo)) ^ 2 + (ehi + (z (u hi) - whi)) ^ 2 +
        ∑ i, hd W (dd u' v' i) ^ 2 := by
      unfold Vfun; rw [hlo', hhi']
    rw [hVf, E1, E2]
    linarith [hsum, hexp, hVe, hFle, hQ, hew]
  -- the invariant
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  by_cases hc : K / ρ ≤ Real.sqrt V
  · have : K ≤ ρ * Real.sqrt V := by rwa [div_le_iff₀ hρ, mul_comm] at hc
    linarith
  · push Not at hc
    have hVlt : V < (K / ρ) ^ 2 := by
      have := Real.sq_sqrt hV0
      nlinarith [Real.sqrt_nonneg V]
    have : ρ * Real.sqrt V ≥ 0 := mul_nonneg hρ.le (Real.sqrt_nonneg _)
    rw [hVm]; linarith

theorem chunk_motion {L : ℕ} (hL : Even L) (H : Z2) (x : Rec) :
    |((chunkRec L ((L / 2 : ℕ) : ℤ) H x).2 : ℝ) - x.2| ≤ L / 2 := by
  rw [expo_chunkRec hL]; simpa using abs_zz_le L H x

theorem runList_snoc (Q : List Chunk) (ch : Chunk) {m : ℕ} (x : Fin m → Rec) :
    runList (Q ++ [ch]) x = chunkList ch.1 ch.2.1 ch.2.2 (runList Q x) := by
  rw [runList_append]; rfl

/-- **Step 3, iterated**: `N` common steering chunks keep `V ≤ (K/ρ)² + K` along the targets, and move every
exponent by at most `N L / 2`. -/
theorem amp {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 < ρ) (hL : Even L)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ w) (u v : Fin m → Rec) (lo hi : Fin m) (hlh : lo ≠ hi)
    (hvlo : v lo = u lo) (hvhi : v hi = u hi) (τlo τhi : ℕ → ℝ)
    (hτ : ∀ n, |τlo (n + 1) - τlo n| ≤ ρ / 8 ∧ |τhi (n + 1) - τhi n| ≤ ρ / 8)
    (W : ℝ) (hW : (L : ℝ) ≤ W) (K Vm : ℝ) (hK : 2 * (L / 10 + ρ / 8) ^ 2 + m * L ^ 2 ≤ K)
    (hVm : Vm = (K / ρ) ^ 2 + K) (hV0 : Vfun u v lo hi (τlo 0) (τhi 0) W ≤ Vm)
    (c : ℤ) (g : Fin m → ℝ) (ρ0 ρg : ℝ)
    (hg : ∀ i, |((u i).2 : ℝ) - g i| ≤ ρ0 ∧ |((v i).2 : ℝ) - g i| ≤ ρ0)
    (hgsep : ∀ i i', i ≠ i' → ¬ ((i = lo ∧ i' = hi) ∨ (i = hi ∧ i' = lo)) → 2 * ρg + L < |g i - g i'|)
    (hwin : ∀ i, (c : ℝ) + ρg ≤ g i ∧ g i ≤ c + (w ^ C : ℕ) - ρg) :
    ∀ N : ℕ, ρ0 + N * L / 2 ≤ ρg → (∀ n ≤ N, (L : ℝ) + 2 * Real.sqrt Vm < τhi n - τlo n) →
      ∃ Q : List Chunk, Q.length = N ∧ (∀ ch ∈ Q, ch.1 = L ∧ ch.2.1 = ((L / 2 : ℕ) : ℤ)) ∧
        Vfun (runList Q u) (runList Q v) lo hi (τlo N) (τhi N) W ≤ Vm ∧
        ∀ i, |((runList Q u i).2 : ℝ) - (u i).2| ≤ N * L / 2 ∧ |((runList Q v i).2 : ℝ) - (v i).2| ≤ N * L / 2 := by
  intro N
  induction N with
  | zero =>
    intro _ _
    have e1 : runList [] u = u := rfl
    have e2 : runList [] v = v := rfl
    exact ⟨[], rfl, by simp, by rw [e1, e2]; exact hV0, fun i => by simp [runList, runRec]⟩
  | succ N ih =>
    intro hρN hactN
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    obtain ⟨Q, hl, hQ, hV, hmot⟩ := ih (by push_cast at hρN; linarith) (fun n hn => hactN n (by omega))
    set u1 := runList Q u
    set v1 := runList Q v
    have hpos : ∀ i, |((u1 i).2 : ℝ) - g i| ≤ ρg ∧ |((v1 i).2 : ℝ) - g i| ≤ ρg := by
      intro i
      have h1 := (hmot i).1; have h2 := (hmot i).2; have h3 := (hg i).1; have h4 := (hg i).2
      push_cast at hρN
      constructor
      · calc |((u1 i).2 : ℝ) - g i| ≤ |((u1 i).2 : ℝ) - (u i).2| + |((u i).2 : ℝ) - g i| := abs_sub_le _ _ _
          _ ≤ ρg := by nlinarith
      · calc |((v1 i).2 : ℝ) - g i| ≤ |((v1 i).2 : ℝ) - (v i).2| + |((v i).2 : ℝ) - g i| := abs_sub_le _ _ _
          _ ≤ ρg := by nlinarith
    obtain ⟨H, hH⟩ := amp_one hS hρ hL hm1 hm2 u1 v1 lo hi hlh
      (by simp only [u1, v1, runList_apply, hvlo]) (by simp only [u1, v1, runList_apply, hvhi])
      (τlo N) (τhi N) (τlo (N + 1)) (τhi (N + 1)) (hτ N).1 (hτ N).2 W hW K Vm hK hVm hV
      (hactN N (by omega)) c g ρg hpos hgsep hwin
    refine ⟨Q ++ [(L, ((L / 2 : ℕ) : ℤ), H)], by simp [hl], ?_, ?_, ?_⟩
    · intro ch hch
      rcases List.mem_append.mp hch with h | h
      · exact hQ ch h
      · simp at h; subst h; simp
    · rw [runList_snoc, runList_snoc]; exact hH
    · intro i
      rw [runList_snoc, runList_snoc]
      have m1 := chunk_motion hL H (u1 i)
      have m2 := chunk_motion hL H (v1 i)
      have h1 := (hmot i).1; have h2 := (hmot i).2
      push_cast
      constructor
      · calc |((chunkRec L ((L / 2 : ℕ) : ℤ) H (u1 i)).2 : ℝ) - (u i).2|
            ≤ |((chunkRec L ((L / 2 : ℕ) : ℤ) H (u1 i)).2 : ℝ) - (u1 i).2| + |((u1 i).2 : ℝ) - (u i).2| :=
              abs_sub_le _ _ _
          _ ≤ (N + 1) * L / 2 := by linarith
      · calc |((chunkRec L ((L / 2 : ℕ) : ℤ) H (v1 i)).2 : ℝ) - (v i).2|
            ≤ |((chunkRec L ((L / 2 : ℕ) : ℤ) H (v1 i)).2 : ℝ) - (v1 i).2| + |((v1 i).2 : ℝ) - (v i).2| :=
              abs_sub_le _ _ _
          _ ≤ (N + 1) * L / 2 := by linarith

end Collatz.Adic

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

/-!
# Step 4 of Proposition 1: merge the spectator copies with one common block

One chunk of `n₁ + n₂` steps, residue `r = r₁ + 2^(n₁) r₂`.  A residue is bad if

* some record's odd count over the first `n₁` steps deviates from `n₁/2` by `T₁` or more, or
* some record's odd count over the last `n₂` steps deviates from `n₂/2` by `T₂` or more, or
* the first part is good, but some spectator's two copies do not merge in the last `n₂` steps.

The first two are Hoeffding (`count_dev`).  For the third, at the cut the copies are related by `Y = 3^p X + z` with
`z ∈ ℤ` (`copies`), `p ≤ P_max` and `log(2 + |z|)` bounded (`nomerge_bound`), and the unequal-exponent estimate of
Appendix A bounds the non-merging continuations.  `step4`: if the union bound is below one, a good residue exists:
every spectator's copies merge, and every record's centred exponent changes by less than `T₁ + T₂`.
-/

namespace Collatz.Adic

open Finset Classical

/-- The odd count of `x` over an `n`-chunk with residue `r` deviates from `n/2` by at least `T`. -/
def Dev (n : ℕ) (T : ℝ) (x : Rec) (r : Z2) : Prop :=
  (n : ℝ) / 2 + T ≤ un n (x.1 + p3 x.2 * r) ∨ (un n (x.1 + p3 x.2 * r) : ℝ) ≤ n / 2 - T

theorem count_dev (n : ℕ) (hn : 0 < n) (T : ℝ) (hT : 0 ≤ T) (x : Rec) :
    ((univ.filter (fun r : Fin (2 ^ n) => Dev n T x ((r : ℕ) : Z2))).card : ℝ) ≤
      2 * 2 ^ n * Real.exp (-2 * T ^ 2 / n) := by
  have hsub : univ.filter (fun r : Fin (2 ^ n) => Dev n T x ((r : ℕ) : Z2)) ⊆
      univ.filter (fun r : Fin (2 ^ n) => (n : ℝ) / 2 + T ≤ un n (x.1 + p3 x.2 * (r : ℕ))) ∪
      univ.filter (fun r : Fin (2 ^ n) => (un n (x.1 + p3 x.2 * (r : ℕ)) : ℝ) ≤ n / 2 - T) := by
    intro r hr
    rw [mem_filter] at hr
    rw [mem_union, mem_filter, mem_filter]
    rcases hr.2 with h | h
    · exact Or.inl ⟨mem_univ _, h⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le (univ.filter (fun r : Fin (2 ^ n) => (n : ℝ) / 2 + T ≤ un n (x.1 + p3 x.2 * (r : ℕ))))
    (univ.filter (fun r : Fin (2 ^ n) => (un n (x.1 + p3 x.2 * (r : ℕ)) : ℝ) ≤ n / 2 - T))
  have h3 := count_hi n x.1 x.2 hn T hT
  have h4 := count_lo n x.1 x.2 hn T hT
  have : ((univ.filter (fun r : Fin (2 ^ n) => Dev n T x ((r : ℕ) : Z2))).card : ℝ) ≤
      (univ.filter (fun r : Fin (2 ^ n) => (n : ℝ) / 2 + T ≤ un n (x.1 + p3 x.2 * (r : ℕ)))).card +
      (univ.filter (fun r : Fin (2 ^ n) => (un n (x.1 + p3 x.2 * (r : ℕ)) : ℝ) ≤ n / 2 - T)).card := by
    exact_mod_cast h1.trans h2
  linarith

theorem log_two_add_le (z : ℤ) (N : ℕ) (hz : |(z : ℝ)| ≤ 3 * 3 ^ N) :
    Real.log (2 + |(z : ℝ)|) ≤ 2 * (N + 2) := by
  have h3 : (1 : ℝ) ≤ 3 ^ N := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < 2 + |(z : ℝ)| := by positivity
  have hle : 2 + |(z : ℝ)| ≤ 3 ^ (N + 2) := by rw [pow_add]; nlinarith
  calc Real.log (2 + |(z : ℝ)|) ≤ Real.log (3 ^ (N + 2)) := Real.log_le_log hpos hle
    _ = (N + 2) * Real.log 3 := by rw [Real.log_pow]; push_cast; ring
    _ ≤ (N + 2) * 2 := by
        gcongr
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    _ = 2 * (N + 2) := by ring

/-- **The non-merging continuations** at a good cut, from the integer displacement and Appendix A. -/
theorem nomerge_bound {C : ℝ} (hC : 0 ≤ C) (hU : CoalescenceU C) (P : List Chunk) (w0 δ : Z2) (α : ℤ) (p : ℕ)
    (n2 : ℕ) (hn2 : 0 < n2) (s : ℤ)
    (hp : (runRec P (w0 + δ, α)).2 = (runRec P (w0, α)).2 + p) (D : ℤ)
    (hD : (3 : Z2) ^ un (len P) ((w0 + δ) + p3 α * pack P 0) * δ = D)
    (Dexp : ℕ) (hDb : |D| ≤ 3 ^ Dexp) (Pmax : ℕ) (hpP : p ≤ Pmax) :
    ((univ.filter (fun rh : Fin (2 ^ n2) => chunkRec n2 s ((rh : ℕ) : Z2) (runRec P (w0, α)) ≠
        chunkRec n2 s ((rh : ℕ) : Z2) (runRec P (w0 + δ, α)))).card : ℝ) ≤
      C * (1 + Pmax + Real.sqrt (2 * (len P + Dexp + Pmax + 2))) / Real.sqrt n2 * 2 ^ n2 := by
  obtain ⟨z, hz, hzb⟩ := copies P w0 δ α p hp D hD
  set X := runRec P (w0, α)
  have hY : runRec P (w0 + δ, α) = (3 ^ p * X.1 + z, X.2 + p) := Prod.ext hz hp
  rw [hY]
  have hc := count_nomerge X p z n2 s
  have hu := hU n2 p z hn2
  -- the size of `z`
  set N := len P + Dexp + Pmax
  have hz3 : |(z : ℝ)| ≤ 3 * 3 ^ N := by
    have h1 : (1 : ℤ) ≤ 2 ^ len P := one_le_pow₀ (by norm_num)
    have h2 : |z| ≤ 2 ^ len P * |z| := le_mul_of_one_le_left (abs_nonneg z) h1
    have a1 : (3 : ℤ) ^ Dexp ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
    have a2 : (3 : ℤ) ^ len P ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
    have a3 : (3 : ℤ) ^ (p + len P) ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
    have : |z| ≤ 3 * 3 ^ N := by linarith
    have : ((|z| : ℤ) : ℝ) ≤ ((3 * 3 ^ N : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have hlog := log_two_add_le z N hz3
  have hmono : C * (1 + p + Real.sqrt (Real.log (2 + |(z : ℝ)|))) / Real.sqrt n2 * 2 ^ n2 ≤
      C * (1 + Pmax + Real.sqrt (2 * (len P + Dexp + Pmax + 2))) / Real.sqrt n2 * 2 ^ n2 := by
    have hs : Real.sqrt (Real.log (2 + |(z : ℝ)|)) ≤ Real.sqrt (2 * (len P + Dexp + Pmax + 2)) := by
      apply Real.sqrt_le_sqrt; simpa [N] using hlog
    have hp' : (p : ℝ) ≤ Pmax := by exact_mod_cast hpP
    gcongr
  calc _ ≤ ((univ.filter (fun h : Fin (2 ^ n2) => ¬ MeetU n2 p z h)).card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := hu
    _ ≤ _ := hmono

/-! ## The counting argument -/

theorem one_le_sum_ite {γ : Type*} [Fintype γ] (q : γ → Prop) [DecidablePred q] (h : ∃ a, q a) :
    (1 : ℝ) ≤ ∑ a, (if q a then (1 : ℝ) else 0) := by
  obtain ⟨a, ha⟩ := h
  have := single_le_sum (f := fun a => if q a then (1 : ℝ) else 0) (fun a _ => by split_ifs <;> norm_num)
    (mem_univ a)
  simpa [ha] using this

/-- **The union bound** over pairs `(x, y)`: low deviations, high deviations, and non-merging after a good low
part. -/
theorem exists_good_pair {α β κ ι : Type*} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
    (d1 : κ → α → Prop) (d2 : κ → α → β → Prop) (sp : ι → Prop) (nm : ι → α → β → Prop)
    (a1 a2 a3 : ℝ)
    (h1 : ∀ k, ((univ.filter (d1 k)).card : ℝ) ≤ a1)
    (h2 : ∀ k x, ((univ.filter (d2 k x)).card : ℝ) ≤ a2)
    (h3 : ∀ i x, sp i → (∀ k, ¬ d1 k x) → ((univ.filter (nm i x)).card : ℝ) ≤ a3)
    (ha3 : 0 ≤ a3)
    (hnum : (Fintype.card κ : ℝ) * a1 * Fintype.card β + Fintype.card α * (Fintype.card κ * a2) +
      Fintype.card α * (Fintype.card ι * a3) < Fintype.card α * Fintype.card β) :
    ∃ x y, (∀ k, ¬ d1 k x) ∧ (∀ k, ¬ d2 k x y) ∧ ∀ i, sp i → ¬ nm i x y := by
  by_contra hno
  push Not at hno
  set I1 : α → ℝ := fun x => ∑ k, (if d1 k x then (1 : ℝ) else 0)
  set I2 : α → β → ℝ := fun x y => ∑ k, (if d2 k x y then (1 : ℝ) else 0)
  set I3 : α → β → ℝ := fun x y => ∑ i, (if sp i ∧ (∀ k, ¬ d1 k x) ∧ nm i x y then (1 : ℝ) else 0)
  have hpt : ∀ x y, (1 : ℝ) ≤ I1 x + I2 x y + I3 x y := by
    intro x y
    have n1 : 0 ≤ I1 x := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have n2 : 0 ≤ I2 x y := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have n3 : 0 ≤ I3 x y := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases g1 : ∀ k, ¬ d1 k x
    · by_cases g2 : ∀ k, ¬ d2 k x y
      · obtain ⟨i, hi, hnm⟩ := hno x y g1 g2
        have : 1 ≤ I3 x y := by
          simp only [I3]; exact one_le_sum_ite (fun i => sp i ∧ (∀ k, ¬ d1 k x) ∧ nm i x y) ⟨i, hi, g1, hnm⟩
        linarith
      · push Not at g2
        have : 1 ≤ I2 x y := one_le_sum_ite _ g2; linarith
    · push Not at g1
      have : 1 ≤ I1 x := one_le_sum_ite _ g1; linarith
  have htot : (Fintype.card α : ℝ) * Fintype.card β ≤ ∑ x, ∑ y, (I1 x + I2 x y + I3 x y) := by
    have : (Fintype.card α : ℝ) * Fintype.card β = ∑ _x : α, ∑ _y : β, (1 : ℝ) := by simp
    rw [this]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => hpt x y
  have s1 : ∑ x : α, ∑ _y : β, I1 x ≤ Fintype.card κ * a1 * Fintype.card β := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum]
    have : ∑ x : α, I1 x ≤ Fintype.card κ * a1 := by
      simp only [I1]; rw [sum_comm]
      calc ∑ k : κ, ∑ x : α, (if d1 k x then (1 : ℝ) else 0) ≤ ∑ _k : κ, a1 :=
            sum_le_sum fun k _ => by rw [sum_boole]; exact h1 k
        _ = Fintype.card κ * a1 := by simp
    have hb : (0 : ℝ) ≤ Fintype.card β := Nat.cast_nonneg _
    nlinarith
  have s2 : ∑ x : α, ∑ y : β, I2 x y ≤ Fintype.card α * (Fintype.card κ * a2) := by
    calc ∑ x : α, ∑ y : β, I2 x y ≤ ∑ _x : α, (Fintype.card κ * a2) := by
          refine sum_le_sum fun x _ => ?_
          simp only [I2]; rw [sum_comm]
          calc ∑ k : κ, ∑ y : β, (if d2 k x y then (1 : ℝ) else 0) ≤ ∑ _k : κ, a2 :=
                sum_le_sum fun k _ => by rw [sum_boole]; exact h2 k x
            _ = Fintype.card κ * a2 := by simp
      _ = Fintype.card α * (Fintype.card κ * a2) := by simp
  have s3 : ∑ x : α, ∑ y : β, I3 x y ≤ Fintype.card α * (Fintype.card ι * a3) := by
    calc ∑ x : α, ∑ y : β, I3 x y ≤ ∑ _x : α, (Fintype.card ι * a3) := by
          refine sum_le_sum fun x _ => ?_
          simp only [I3]; rw [sum_comm]
          calc ∑ i : ι, ∑ y : β, (if sp i ∧ (∀ k, ¬ d1 k x) ∧ nm i x y then (1 : ℝ) else 0)
              ≤ ∑ _i : ι, a3 := by
                refine sum_le_sum fun i _ => ?_
                rw [sum_boole]
                by_cases hc : sp i ∧ ∀ k, ¬ d1 k x
                · refine le_trans ?_ (h3 i x hc.1 hc.2)
                  exact_mod_cast card_le_card (fun y hy => by
                    simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.2.2)
                · have : (univ.filter (fun y => sp i ∧ (∀ k, ¬ d1 k x) ∧ nm i x y)) = ∅ := by
                    ext y; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
                    intro h; exact hc ⟨h.1, h.2.1⟩
                  rw [this]; simpa using ha3
            _ = Fintype.card ι * a3 := by simp
      _ = Fintype.card α * (Fintype.card ι * a3) := by simp
  have hsplit : ∑ x : α, ∑ y : β, (I1 x + I2 x y + I3 x y) =
      ∑ x : α, ∑ _y : β, I1 x + ∑ x : α, ∑ y : β, I2 x y + ∑ x : α, ∑ y : β, I3 x y := by
    simp only [sum_add_distrib]
  linarith

/-- The records of both lists. -/
noncomputable def recOf {m : ℕ} (u v : Fin m → Rec) (k : Fin m × Bool) : Rec := if k.2 then v k.1 else u k.1

/-- The non-merging continuations of one spectator at a good cut. -/
theorem spect_bound {C : ℝ} (hC : 0 ≤ C) (hU : CoalescenceU C) {m : ℕ} (u v : Fin m → Rec)
    (Q : List Chunk) (bi : Z2) (αi ei : ℤ) (i : Fin m)
    (hu : u i = runRec Q (bi, αi)) (hv : v i = runRec Q (bi + p3 ei, αi))
    (Emax Gap0 : ℕ) (he : |ei| ≤ Emax) (hgap : |(v i).2 - (u i).2| ≤ Gap0)
    (n1 n2 : ℕ) (hn2 : 0 < n2) (s : ℤ) (T1 : ℝ)
    (hlow : (Emax : ℝ) + T1 ≤ n1 / 2) (Pmax : ℕ) (hP : (Gap0 : ℝ) + 2 * T1 ≤ Pmax) (rl : Z2)
    (gu : ¬ Dev n1 T1 (u i) rl) (gv : ¬ Dev n1 T1 (v i) rl) :
    ((univ.filter (fun rh : Fin (2 ^ n2) => chunkRec n2 s ((rh : ℕ) : Z2) (chunkRec n1 0 rl (u i)) ≠
        chunkRec n2 s ((rh : ℕ) : Z2) (chunkRec n1 0 rl (v i)))).card : ℝ) ≤
      C * (1 + Pmax + Real.sqrt (2 * (len Q + n1 + (len Q + n1 + Emax) + Pmax + 2))) / Real.sqrt n2 * 2 ^ n2 := by
  set P := Q ++ [(n1, (0 : ℤ), rl)]
  have hXu : chunkRec n1 0 rl (u i) = runRec P (bi, αi) := by rw [runRec_append, ← hu]; rfl
  have hXv : chunkRec n1 0 rl (v i) = runRec P (bi + p3 ei, αi) := by rw [runRec_append, ← hv]; rfl
  have hlenP : len P = len Q + n1 := by simp [P, len]
  have hssP : ssum P = ssum Q := by simp [P, ssum]
  simp only [Dev, not_or, not_le] at gu gv
  set uu := un n1 ((u i).1 + p3 (u i).2 * rl)
  set uv := un n1 ((v i).1 + p3 (v i).2 * rl)
  have hX1u2 : (chunkRec n1 0 rl (u i)).2 = (u i).2 + uu := by simp only [chunkRec, sub_zero, uu]
  have hX1v2 : (chunkRec n1 0 rl (v i)).2 = (v i).2 + uv := by simp only [chunkRec, sub_zero, uv]
  have hgr : |((v i).2 : ℝ) - (u i).2| ≤ Gap0 := by exact_mod_cast hgap
  have hlowu : (Emax : ℝ) < uu := by linarith [gu.1]
  have hlowv : (Emax : ℝ) < uv := by linarith [gv.1]
  have hDexp : ∀ (uY : ℕ) (σ : ℤ), uY ≤ len P → (Emax : ℤ) < uY → (σ = 1 ∨ σ = -1) →
      ∃ D : ℤ, (3 : Z2) ^ uY * (σ * p3 ei) = D ∧ |D| ≤ 3 ^ (len Q + n1 + Emax) := by
    intro uY σ huY hEu hσ
    have hnn : 0 ≤ (uY : ℤ) + ei := by have := (abs_le.mp he).1; omega
    refine ⟨σ * 3 ^ ((uY : ℤ) + ei).toNat, ?_, ?_⟩
    · have : (3 : Z2) ^ uY * p3 ei = 3 ^ ((uY : ℤ) + ei).toNat := by
        rw [← p3_nat, ← p3_nat, ← p3_add, Int.toNat_of_nonneg hnn]
      push_cast; rw [← this]; ring
    · have hb : ((uY : ℤ) + ei).toNat ≤ len Q + n1 + Emax := by
        have := (abs_le.mp he).2; rw [← hlenP]; omega
      rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul, abs_neg, abs_pow] <;>
        exact (pow_le_pow_right₀ (by norm_num) hb).trans_eq' (by norm_num)
  have hpbound : ∀ d : ℤ, d = (chunkRec n1 0 rl (v i)).2 - (chunkRec n1 0 rl (u i)).2 → |d| ≤ Pmax := by
    intro d hd
    have : |(d : ℝ)| ≤ Pmax := by
      rw [hd, hX1u2, hX1v2]; push_cast
      have := abs_le.mp hgr; rw [abs_le]; constructor <;> linarith [gu.1, gu.2, gv.1, gv.2]
    exact_mod_cast this
  rcases le_total (chunkRec n1 0 rl (u i)).2 (chunkRec n1 0 rl (v i)).2 with hle | hle
  · set p := ((chunkRec n1 0 rl (v i)).2 - (chunkRec n1 0 rl (u i)).2).toNat
    have hp : (runRec P (bi + p3 ei, αi)).2 = (runRec P (bi, αi)).2 + p := by
      rw [← hXu, ← hXv]; simp only [p]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have hpP : p ≤ Pmax := by
      have := hpbound _ rfl; simp only [p]; rw [abs_le] at this; omega
    have huY : (un (len P) ((bi + p3 ei, αi).1 + p3 (bi + p3 ei, αi).2 * pack P 0) : ℤ) =
        (runRec P (bi + p3 ei, αi)).2 - αi + ssum P := run_un P (bi + p3 ei, αi) 0
    have hEu : (Emax : ℤ) < un (len P) ((bi + p3 ei, αi).1 + p3 (bi + p3 ei, αi).2 * pack P 0) := by
      rw [huY, ← hXv, hX1v2, hssP]
      have hexpv := (runRec_expo Q (bi + p3 ei, αi)).1
      rw [← hv] at hexpv
      have : (Emax : ℤ) < uv := by exact_mod_cast hlowv
      simp only at hexpv; omega
    obtain ⟨D, hD, hDb⟩ := hDexp _ 1 (un_le _ _) hEu (Or.inl rfl)
    simp only [Int.cast_one, one_mul] at hD
    have := nomerge_bound hC hU P bi (p3 ei) αi p n2 hn2 s hp D hD _ hDb Pmax hpP
    rw [hXu, hXv]
    refine this.trans (le_of_eq ?_)
    rw [hlenP]; push_cast; ring
  · set p := ((chunkRec n1 0 rl (u i)).2 - (chunkRec n1 0 rl (v i)).2).toNat
    have e0 : bi + p3 ei + -p3 ei = bi := by ring
    have hp : (runRec P (bi + p3 ei + -p3 ei, αi)).2 = (runRec P (bi + p3 ei, αi)).2 + p := by
      rw [e0, ← hXu, ← hXv]; simp only [p]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have hpP : p ≤ Pmax := by
      have := hpbound _ rfl; simp only [p]; rw [abs_le] at this; omega
    have huY : (un (len P) ((bi + p3 ei + -p3 ei, αi).1 + p3 (bi + p3 ei + -p3 ei, αi).2 * pack P 0) : ℤ) =
        (runRec P (bi + p3 ei + -p3 ei, αi)).2 - αi + ssum P := run_un P (bi + p3 ei + -p3 ei, αi) 0
    have hEu : (Emax : ℤ) < un (len P) ((bi + p3 ei + -p3 ei, αi).1 + p3 (bi + p3 ei + -p3 ei, αi).2 * pack P 0) := by
      rw [huY, e0, ← hXu, hX1u2, hssP]
      have hexpu := (runRec_expo Q (bi, αi)).1
      rw [← hu] at hexpu
      have : (Emax : ℤ) < uu := by exact_mod_cast hlowu
      simp only at hexpu; omega
    obtain ⟨D, hD, hDb⟩ := hDexp _ (-1) (un_le _ _) hEu (Or.inr rfl)
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hD
    have := nomerge_bound hC hU P (bi + p3 ei) (-p3 ei) αi p n2 hn2 s hp D hD _ hDb Pmax hpP
    rw [e0] at this
    rw [hXu, hXv]
    have hcomm : (univ.filter (fun rh : Fin (2 ^ n2) => chunkRec n2 s ((rh : ℕ) : Z2) (runRec P (bi, αi)) ≠
        chunkRec n2 s ((rh : ℕ) : Z2) (runRec P (bi + p3 ei, αi)))) =
        (univ.filter (fun rh : Fin (2 ^ n2) => chunkRec n2 s ((rh : ℕ) : Z2) (runRec P (bi + p3 ei, αi)) ≠
        chunkRec n2 s ((rh : ℕ) : Z2) (runRec P (bi, αi)))) := by
      ext rh; simp only [mem_filter, mem_univ, true_and]; exact ne_comm
    rw [hcomm]
    refine this.trans (le_of_eq ?_)
    rw [hlenP]; push_cast; ring

/-- The odd count of a split chunk is the sum of the odd counts of its parts. -/
theorem un_split (n1 n2 : ℕ) (s : ℤ) (r1 r2 : Z2) (X : Rec) :
    (un (n1 + n2) (X.1 + p3 X.2 * (r1 + 2 ^ n1 * r2)) : ℤ) =
      un n1 (X.1 + p3 X.2 * r1) + un n2 ((chunkRec n1 0 r1 X).1 + p3 (chunkRec n1 0 r1 X).2 * r2) := by
  have h := congrArg Prod.snd (chunk_split n1 n2 s r1 r2 X)
  simp only [chunkRec] at h ⊢
  linarith

/-- **Step 4.**  If the union bound is below one, a single block residue `r` merges the two copies of every
spectator and moves every record's odd count by less than `T₁ + T₂` from the mean. -/
theorem step4 {C : ℝ} (hC : 0 ≤ C) (hU : CoalescenceU C) {m : ℕ} (u v : Fin m → Rec) (sp : Fin m → Prop)
    (Q : List Chunk) (LQ : ℕ) (hLQ : len Q ≤ LQ) (b : Fin m → Z2) (α e : Fin m → ℤ)
    (hu : ∀ i, sp i → u i = runRec Q (b i, α i)) (hv : ∀ i, sp i → v i = runRec Q (b i + p3 (e i), α i))
    (Emax Gap0 : ℕ) (he : ∀ i, sp i → |e i| ≤ Emax) (hgap : ∀ i, sp i → |(v i).2 - (u i).2| ≤ Gap0)
    (n1 n2 : ℕ) (hn1 : 0 < n1) (hn2 : 0 < n2) (s : ℤ) (T1 T2 : ℝ) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (hlow : (Emax : ℝ) + T1 ≤ n1 / 2) (Pmax : ℕ) (hP : (Gap0 : ℝ) + 2 * T1 ≤ Pmax)
    (hnum : (m * 2 : ℝ) * (2 * 2 ^ n1 * Real.exp (-2 * T1 ^ 2 / n1)) * 2 ^ n2 +
      2 ^ n1 * ((m * 2 : ℝ) * (2 * 2 ^ n2 * Real.exp (-2 * T2 ^ 2 / n2))) +
      2 ^ n1 * (m * (C * (1 + Pmax + Real.sqrt (2 * (LQ + n1 + (LQ + n1 + Emax) + Pmax + 2))) /
        Real.sqrt n2 * 2 ^ n2)) < 2 ^ n1 * 2 ^ n2) :
    ∃ rl rh : ℕ, (∀ i, sp i → chunkRec (n1 + n2) s (rl + 2 ^ n1 * rh) (u i) =
        chunkRec (n1 + n2) s (rl + 2 ^ n1 * rh) (v i)) ∧
      ∀ k : Fin m × Bool, |(un (n1 + n2) ((recOf u v k).1 + p3 (recOf u v k).2 * (rl + 2 ^ n1 * rh)) : ℝ) -
        (n1 + n2 : ℝ) / 2| < T1 + T2 := by
  have hB : 0 ≤ C * (1 + Pmax + Real.sqrt (2 * (LQ + n1 + (LQ + n1 + Emax) + Pmax + 2))) /
      Real.sqrt n2 * 2 ^ n2 := by positivity
  set B := C * (1 + Pmax + Real.sqrt (2 * (LQ + n1 + (LQ + n1 + Emax) + Pmax + 2))) /
      Real.sqrt n2 * 2 ^ n2 with hBdef
  have cκ : (Fintype.card (Fin m × Bool) : ℝ) = m * 2 := by simp
  have cι : (Fintype.card (Fin m) : ℝ) = m := by simp
  have cα : (Fintype.card (Fin (2 ^ n1)) : ℝ) = 2 ^ n1 := by simp
  have cβ : (Fintype.card (Fin (2 ^ n2)) : ℝ) = 2 ^ n2 := by simp
  have hnum' : (Fintype.card (Fin m × Bool) : ℝ) * (2 * 2 ^ n1 * Real.exp (-2 * T1 ^ 2 / n1)) *
      Fintype.card (Fin (2 ^ n2)) + Fintype.card (Fin (2 ^ n1)) * (Fintype.card (Fin m × Bool) *
      (2 * 2 ^ n2 * Real.exp (-2 * T2 ^ 2 / n2))) + Fintype.card (Fin (2 ^ n1)) * (Fintype.card (Fin m) * B) <
      Fintype.card (Fin (2 ^ n1)) * Fintype.card (Fin (2 ^ n2)) := by
    rw [cκ, cι, cα, cβ]; exact hnum
  have h3 : ∀ (i : Fin m) (x : Fin (2 ^ n1)), sp i →
      (∀ k, ¬ Dev n1 T1 (recOf u v k) ((x : ℕ) : Z2)) →
      ((univ.filter (fun y : Fin (2 ^ n2) => chunkRec n2 s ((y : ℕ) : Z2) (chunkRec n1 0 ((x : ℕ) : Z2) (u i)) ≠
        chunkRec n2 s ((y : ℕ) : Z2) (chunkRec n1 0 ((x : ℕ) : Z2) (v i)))).card : ℝ) ≤ B := by
    intro i x hi hg
    refine (spect_bound hC hU u v Q (b i) (α i) (e i) i (hu i hi) (hv i hi) Emax Gap0 (he i hi)
      (hgap i hi) n1 n2 hn2 s T1 hlow Pmax hP _ (hg (i, false)) (hg (i, true))).trans ?_
    rw [hBdef]
    have hq : ((len Q : ℕ) : ℝ) ≤ LQ := by exact_mod_cast hLQ
    gcongr
  obtain ⟨x, y, g1, g2, g3⟩ := exists_good_pair (α := Fin (2 ^ n1)) (β := Fin (2 ^ n2))
    (κ := Fin m × Bool) (ι := Fin m)
    (fun k x => Dev n1 T1 (recOf u v k) ((x : ℕ) : Z2))
    (fun k x y => Dev n2 T2 (chunkRec n1 0 ((x : ℕ) : Z2) (recOf u v k)) ((y : ℕ) : Z2))
    sp (fun i x y => chunkRec n2 s ((y : ℕ) : Z2) (chunkRec n1 0 ((x : ℕ) : Z2) (u i)) ≠
        chunkRec n2 s ((y : ℕ) : Z2) (chunkRec n1 0 ((x : ℕ) : Z2) (v i)))
    _ _ B
    (fun k => count_dev n1 hn1 T1 hT1 _)
    (fun k x => count_dev n2 hn2 T2 hT2 _)
    (fun i x hi hg => by convert h3 i x hi hg) hB hnum'
  refine ⟨x, y, fun i hi => ?_, fun k => ?_⟩
  · rw [chunk_split, chunk_split]
    have := g3 i hi
    push Not at this
    exact_mod_cast this
  · have a1 := g1 k
    have a2 := g2 k
    simp only [Dev, not_or, not_le] at a1 a2
    have hs := un_split n1 n2 s ((x : ℕ) : Z2) ((y : ℕ) : Z2) (recOf u v k)
    have hs' : (un (n1 + n2) ((recOf u v k).1 + p3 (recOf u v k).2 * (((x : ℕ) : Z2) + 2 ^ n1 * ((y : ℕ) : Z2))) : ℝ) =
        un n1 ((recOf u v k).1 + p3 (recOf u v k).2 * ((x : ℕ) : Z2)) +
        un n2 ((chunkRec n1 0 ((x : ℕ) : Z2) (recOf u v k)).1 +
          p3 (chunkRec n1 0 ((x : ℕ) : Z2) (recOf u v k)).2 * ((y : ℕ) : Z2)) := by exact_mod_cast hs
    rw [hs', abs_lt]; constructor <;> linarith

end Collatz.Adic
