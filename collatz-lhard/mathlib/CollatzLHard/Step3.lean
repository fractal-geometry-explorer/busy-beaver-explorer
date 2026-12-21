import CollatzLHard.Step2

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
