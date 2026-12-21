import CollatzLHard.Step4

/-!
# Tools for assembling Proposition 1

* `phase_coord`: a phase (path tracking along a linear path, then a hold) stated coordinatewise, starting from the
  actual exponents.
* `switch_shift`: the residue `r + 3^(−a)` acting on `(b, α)` equals the residue `r` acting on `(b + 3^(α−a), α)`.
* the grid `γ` of Step 1 and its separation.
-/

namespace Collatz.Adic

open Finset

theorem norm_le_of_coord {m : ℕ} (v : Vec m) (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, |v i| ≤ M) : ‖v‖ ≤ m * M := by
  rw [EuclideanSpace.norm_eq]
  have hs : ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin m, M ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have hm : (1 : ℝ) ≤ m ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact Or.inr h0
    · exact Or.inl (by exact_mod_cast h0)
  rcases hm with hm | hm
  · rw [Real.sqrt_le_left (by positivity)]
    refine hs.trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [sq_nonneg M]
  · subst hm; simp

/-- The vector with coordinates `f`. -/
noncomputable def vec {m : ℕ} (f : Fin m → ℝ) : Vec m := (WithLp.equiv 2 _).symm f

@[simp] theorem vec_apply {m : ℕ} (f : Fin m → ℝ) (i : Fin m) : vec f i = f i := rfl

@[simp] theorem expo_apply {m : ℕ} (x : Fin m → Rec) (i : Fin m) : expo x i = ((x i).2 : ℝ) := rfl

/-- **A phase, coordinatewise**: from the actual exponents to targets `τ`, in `N` tracking chunks and `Nh` holding
chunks. -/
theorem phase_coord {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 < ρ) (hL : Even L) (hL25 : 25 ≤ L)
    {m : ℕ} (x0 : Fin m → Rec) (hm1 : 1 ≤ m) (hm : m ≤ w) (τ : Fin m → ℝ) (N Nh : ℕ) (hN : 0 < N)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ i, |τ i - (x0 i).2| ≤ M) (hspeed : 4 * (m * M) ≤ ρ * N)
    (E δ : ℝ) (hδ : m * L / 10 + ρ / 4 ≤ δ) (hE : E = δ ^ 2 / ρ + δ)
    (hgapA : ∀ i j : Fin m, i < j → (L : ℝ) + 2 * E < (x0 j).2 - (x0 i).2)
    (hgapB : ∀ i j : Fin m, i < j → (L : ℝ) + 2 * E < τ j - τ i)
    (hwinA : ∀ i, E ≤ (x0 i).2 ∧ ((x0 i).2 : ℝ) ≤ (w ^ C : ℕ) - E)
    (hwinB : ∀ i, E ≤ τ i ∧ τ i ≤ (w ^ C : ℕ) - E)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : HistB x0 β) :
    ∃ P : List Chunk, P.length = N + Nh ∧ (∀ ch ∈ P, ch.1 = L ∧ ch.2.1 = ((L / 2 : ℕ) : ℤ)) ∧
      (∀ i, |((runList P x0 i).2 : ℝ) - τ i| ≤ E) ∧
      HistB (runList P x0) (β / 2 ^ (N + Nh) + 2 * (3 / 2) ^ L) := by
  have hE0 : 0 ≤ E := by
    have : 0 ≤ δ := le_trans (by positivity) hδ
    rw [hE]; positivity
  have hspeed' : 4 * ‖vec τ - expo x0‖ ≤ ρ * N := by
    refine le_trans ?_ hspeed
    have := norm_le_of_coord (vec τ - expo x0) M hM0 (fun i => by simpa using hM i)
    linarith
  obtain ⟨P, hlen, hch, herr, hh⟩ := phase hS hρ hL hL25 x0 hm1 hm (expo x0) (vec τ) N Nh hN hspeed' E δ hδ hE
    (by simpa using hE0) (fun i j hij => by simpa using hgapA i j hij) (fun i j hij => by simpa using hgapB i j hij)
    (fun i => by simpa using hwinA i) (fun i => by simpa using hwinB i) hβ0 hβ
  refine ⟨P, hlen, hch, fun i => ?_, hh⟩
  have := coord_le_norm (expo (runList P x0) - vec τ) i
  simpa using this.trans herr

/-- **The switch residue as an offset shift.** -/
theorem switch_shift (k : ℕ) (s : ℤ) (r : Z2) (b : Z2) (α a : ℤ) :
    chunkRec k s (r + p3 (-a)) (b, α) = chunkRec k s r (b + p3 (α - a), α) := by
  simp only [chunkRec]
  have : b + p3 α * (r + p3 (-a)) = b + p3 (α - a) + p3 α * r := by
    rw [mul_add, ← p3_add, sub_eq_add_neg]; ring
  rw [this]

theorem runList_comp {m : ℕ} (P : List Chunk) (v : Fin m → Rec) (σ : Fin m → Fin m) :
    runList P (v ∘ σ) = runList P v ∘ σ := rfl

/-- Unit programs with `s = 0` raise each exponent by at most their length. -/
theorem unit_expo (P : List Chunk) (hs : ssum P = 0) (x : Rec) :
    x.2 ≤ (runRec P x).2 ∧ (runRec P x).2 ≤ x.2 + len P := by
  have := runRec_expo P x; rw [hs] at this; constructor <;> linarith [this.1, this.2]

/-! ## The grid of Step 1 -/

/-- Grid positions: label `i` at `(i+1)D`, except that the active pair `lo, lo+1` sits at gap `R` around the
midpoint of their two positions. -/
noncomputable def grid (D R : ℝ) (lo i : ℕ) : ℝ :=
  if i = lo then (i + 1) * D + D / 2 - R / 2 else if i = lo + 1 then (i + 1) * D - D / 2 + R / 2 else (i + 1) * D

theorem grid_act (D R : ℝ) (lo : ℕ) : grid D R lo (lo + 1) - grid D R lo lo = R := by
  simp only [grid, show lo + 1 ≠ lo by omega, ite_false, ite_true]; push_cast; ring

theorem grid_near (D R : ℝ) (hR : 0 ≤ R) (hRD : R ≤ D) (lo i : ℕ) : |grid D R lo i - (i + 1) * D| ≤ D / 2 := by
  unfold grid; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem grid_sep (D R : ℝ) (hR : 0 ≤ R) (hRD : R ≤ D) (lo i j : ℕ) (hij : i < j) (hna : ¬ (i = lo ∧ j = lo + 1)) :
    D / 2 - R / 2 ≤ grid D R lo j - grid D R lo i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hD : 0 ≤ D := hR.trans hRD
  have hk : (0 : ℝ) ≤ k * D := by positivity
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    simp only [add_zero] at hna ⊢
    unfold grid
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> first | omega | (push_cast; nlinarith)
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have hkD : D ≤ k * D := by nlinarith
    unfold grid
    split_ifs <;> push_cast <;> nlinarith

theorem idx_gap (D : ℝ) (hD : 0 ≤ D) (i j : ℕ) (h : i < j) : D ≤ ((j : ℝ) + 1) * D - ((i : ℝ) + 1) * D := by
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  nlinarith

theorem idx_range (D : ℝ) (hD : 0 ≤ D) {m : ℕ} (i : Fin m) :
    D ≤ (((i : ℕ) : ℝ) + 1) * D ∧ (((i : ℕ) : ℝ) + 1) * D ≤ m * D := by
  have b1 : (1 : ℝ) ≤ (i : ℕ) + 1 := by have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _; linarith
  have b2 : ((i : ℕ) : ℝ) + 1 ≤ m := by have : (i : ℕ) + 1 ≤ m := i.2; exact_mod_cast this
  constructor <;> nlinarith

end Collatz.Adic
