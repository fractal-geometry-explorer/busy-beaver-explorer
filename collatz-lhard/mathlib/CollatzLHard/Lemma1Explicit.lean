import CollatzLHard.Assembly
import CollatzLHard.Bound6
import CollatzLHard.Reaching

/-!
# Lemma 1 with explicit parameters

`lemma1_explicit` puts the pieces together: the assembly (`lemma1_core`), the bound (6) at good exponents
(`bound6_gfun`), and the occupation bound for every ordered pair of records (`pair_occ_le`) with a union bound.
Every hypothesis is a finite, checkable inequality between the parameters:

* `t ≥ 2`, `N = 2^(t+1)`, `P = 2^(t−1)`; `T` a set of odd frequencies on which `pf t` has Fourier mass at least `α²`
  (the Fourier claim, from estimate (1), gives `α² = 0.99` with `T = B`);
* the exceptional set `E = Eset t T β²` (its size is at most `|T|/β²` by `card_Eset_le`);
* a window `[W, 2W)` of starts with `2W + t ≤ L`, exponents separated by more than `2W`, all differences at most
  `Dmax − 2W`;
* `β√m ≤ α/√m`; `m² (log₂ Dmax + 4) |E| (2W/2^(t−2) + 4√(2W)) ≤ W/2`; and `2ρ + 2m²L e^(−L/50) < η/4` with
  `η = (α/√m − β√m)²/√m`.

Then the closed ball of radius `ρ` lies in the convex hull of the centred odd-count vectors of the residues
`H < 2^L` that obey the count bounds `0.4L ≤ u_i ≤ 0.6L`.
-/

namespace Collatz

open Finset

variable {m : ℕ} (b : Fin m → ℤ) (a : Fin m → ℕ)

/-- The pair of records `i, j` at time `J` is the chain state reached from `(b_i, a_i, b_j, a_j)`. -/
theorem pD_pstate (i j : Fin m) (J h : ℕ) :
    pD (pstate J ⟨b i, a i, b j, a j⟩ h) = ((As b a J h i : ℕ) : ℤ) - (As b a J h j : ℕ) := by
  simp only [pD, pstate, As]; push_cast; ring

theorem two_mul_pow_sub_two (t : ℕ) (ht : 2 ≤ t) : 2 * 2 ^ (t - 2) = 2 ^ (t - 1) := by
  rw [show t - 1 = (t - 2) + 1 by omega, pow_succ]; ring

/-- **Lemma 1** (integer offsets, explicit parameters). -/
theorem lemma1_explicit (hm : 0 < m) (t : ℕ) (ht : 2 ≤ t) (T : Finset (ZMod (2 ^ (t + 1))))
    {α β : ℝ} (hα0 : 0 ≤ α) (hα : α ^ 2 ≤ mass (pf t) T) (hβ0 : 0 ≤ β)
    (W L Dmax : ℕ) (hW : 0 < W) (hWL : 2 * W + t ≤ L)
    (hsep : ∀ i j, i ≠ j → (2 * W : ℤ) < |(a i : ℤ) - a j| ∧ |(a i : ℤ) - a j| + 2 * W ≤ Dmax)
    (hab : β * Real.sqrt m ≤ α / Real.sqrt m)
    (hreach : (m : ℝ) ^ 2 * ((Nat.log 2 Dmax + 4) * ((Eset t T (β ^ 2)).card *
      ((2 * W : ℕ) / (2 ^ (t - 2) : ℕ) + 4 * Real.sqrt (2 * W : ℕ)))) ≤ W / 2)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hnum : 2 * ρ + 2 * m ^ 2 * L * Real.exp (-(L : ℝ) / 50) <
      (α / Real.sqrt m - β * Real.sqrt m) ^ 2 / Real.sqrt m / 4) :
    Metric.closedBall 0 ρ ⊆ convexHull ℝ (uvec b a L '' {H | H < 2 ^ L ∧ Permitted b a L H}) := by
  classical
  set E := Eset t T (β ^ 2)
  set good : ℕ → ℕ → Prop := fun J h => ∀ i j, i ≠ j → expo t (As b a J h i) (As b a J h j) ∉ E
  set η := (α / Real.sqrt m - β * Real.sqrt m) ^ 2 / Real.sqrt m
  have hL0 : 0 < L := by omega
  have hL : ∀ J ∈ Ico W (2 * W), J + (t + 1) ≤ L := by
    intro J hJ; have := (mem_Ico.mp hJ).2; omega
  refine lemma1_core b a hm W t L hW hL0 hL good η ρ hρ ?_ ?_ hnum
  · -- the bound (6)
    intro l' hl J _ h hh
    have hsq : ∑ j, (l' j) ^ 2 = 1 := by
      have := EuclideanSpace.norm_eq l'
      rw [hl] at this
      have h1 : ∑ j, ‖l'.ofLp j‖ ^ 2 = 1 := by
        have h0 : 0 ≤ ∑ j, ‖l'.ofLp j‖ ^ 2 := sum_nonneg fun _ _ => by positivity
        have := congrArg (· ^ 2) this
        simp only [one_pow, Real.sq_sqrt h0] at this
        exact this.symm
      simpa [Real.norm_eq_abs, sq_abs] using h1
    exact bound6_gfun hm t ht T hα0 hα hβ0 (Bs b a J h) (As b a J h) (mem_filter.mp hh).2
      (fun i => l' i) hsq hab
  · -- good exponents at a random start with probability at least 1/2
    set m' := 2 ^ (t - 2) with hm'
    have hm'0 : 0 < m' := by positivity
    have h2m : 2 * m' = 2 ^ (t - 1) := two_mul_pow_sub_two t ht
    set Bnd : ℝ := (Nat.log 2 Dmax + 4) * (E.card * ((2 * W : ℕ) / (m' : ℕ) + 4 * Real.sqrt (2 * W : ℕ)))
    have hBnd0 : 0 ≤ Bnd := by positivity
    set Q : PS → Prop := fun σ => Int.toNat (pD σ % (2 * m' : ℕ)) ∈ E
    -- one pair
    have hpair : ∀ i j, i ≠ j → ∑ J ∈ Ico W (2 * W),
        (∑ h ∈ range (2 ^ J), if expo t (As b a J h i) (As b a J h j) ∈ E then (1 : ℝ) else 0) / 2 ^ J ≤ Bnd := by
      intro i j hij
      have hrw : ∀ J, (∑ h ∈ range (2 ^ J), if expo t (As b a J h i) (As b a J h j) ∈ E then (1 : ℝ) else 0) / 2 ^ J
          = pr pstep Q J ⟨b i, a i, b j, a j⟩ := by
        intro J
        rw [pr_eq_count]
        congr 1
        refine sum_congr rfl fun h _ => ?_
        have : Q (pstate J ⟨b i, a i, b j, a j⟩ h) ↔ expo t (As b a J h i) (As b a J h j) ∈ E := by
          simp only [Q, pD_pstate, expo, h2m]
        simp only [this]
      simp only [hrw]
      obtain ⟨s1, s2⟩ := hsep i j hij
      calc ∑ J ∈ Ico W (2 * W), pr pstep Q J ⟨b i, a i, b j, a j⟩
          ≤ ∑ J ∈ range (2 * W), pr pstep Q J ⟨b i, a i, b j, a j⟩ :=
            sum_le_sum_of_subset_of_nonneg (fun J hJ => mem_range.mpr (mem_Ico.mp hJ).2)
              (fun J _ _ => pr_nonneg pstep Q J _)
        _ = occ pstep Q (2 * W) ⟨b i, a i, b j, a j⟩ := rfl
        _ ≤ _ := by
            have := pair_occ_le m' hm'0 E (2 * W) Dmax ⟨b i, a i, b j, a j⟩
              (by simp only [pD]; push_cast; exact s1) (by simp only [pD]; push_cast; exact s2)
            exact this
    -- union bound
    have hbad : ∀ J h, (if good J h then (0 : ℝ) else 1) ≤
        ∑ i, ∑ j, if i ≠ j then (if expo t (As b a J h i) (As b a J h j) ∈ E then (1 : ℝ) else 0) else 0 := by
      intro J h
      have hnn : ∀ i j : Fin m, (0 : ℝ) ≤
          if i ≠ j then (if expo t (As b a J h i) (As b a J h j) ∈ E then (1 : ℝ) else 0) else 0 := by
        intro i j; split_ifs <;> norm_num
      split_ifs with hg
      · exact sum_nonneg fun i _ => sum_nonneg fun j _ => hnn i j
      · have hg' : ¬ ∀ i j, i ≠ j → expo t (As b a J h i) (As b a J h j) ∉ E := hg
        push Not at hg'
        obtain ⟨i, j, hij, hE⟩ := hg'
        refine le_trans ?_ (single_le_sum (fun i _ => sum_nonneg fun j _ => hnn i j) (mem_univ i))
        refine le_trans ?_ (single_le_sum (fun j _ => hnn i j) (mem_univ j))
        simp [hij, hE]
    have hcount : ∀ J, (((range (2 ^ J)).filter (good J)).card : ℝ) / 2 ^ J =
        1 - (∑ h ∈ range (2 ^ J), if good J h then (0 : ℝ) else 1) / 2 ^ J := by
      intro J
      have h1 := card_filter_add_card_filter_not (s := range (2 ^ J)) (good J)
      rw [card_range] at h1
      have h1' : (((range (2 ^ J)).filter (good J)).card : ℝ) +
          ((range (2 ^ J)).filter (fun h => ¬ good J h)).card = 2 ^ J := by exact_mod_cast h1
      have h2 : ∑ h ∈ range (2 ^ J), (if good J h then (0 : ℝ) else 1) =
          ((range (2 ^ J)).filter (fun h => ¬ good J h)).card := by
        rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
      rw [h2]
      field_simp
      linarith
    have htot : ∑ J ∈ Ico W (2 * W), (∑ h ∈ range (2 ^ J), if good J h then (0 : ℝ) else 1) / 2 ^ J ≤
        m ^ 2 * Bnd := by
      calc _ ≤ ∑ J ∈ Ico W (2 * W), (∑ h ∈ range (2 ^ J), ∑ i, ∑ j, if i ≠ j then
              (if expo t (As b a J h i) (As b a J h j) ∈ E then (1 : ℝ) else 0) else 0) / 2 ^ J :=
            sum_le_sum fun J _ => div_le_div_of_nonneg_right (sum_le_sum fun h _ => hbad J h) (by positivity)
        _ = ∑ i, ∑ j, if i ≠ j then ∑ J ∈ Ico W (2 * W),
              (∑ h ∈ range (2 ^ J), if expo t (As b a J h i) (As b a J h j) ∈ E then (1 : ℝ) else 0) / 2 ^ J
              else 0 := by
            have e1 : ∀ J, ∑ h ∈ range (2 ^ J), ∑ i, ∑ j, (if i ≠ j then
                (if expo t (As b a J h i) (As b a J h j) ∈ E then (1 : ℝ) else 0) else 0) =
                ∑ i, ∑ j, ∑ h ∈ range (2 ^ J), (if i ≠ j then
                (if expo t (As b a J h i) (As b a J h j) ∈ E then (1 : ℝ) else 0) else 0) := by
              intro J; rw [sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [sum_comm]
            simp only [e1, sum_div]
            rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun j _ => ?_
            split_ifs with hij
            · simp
            · simp
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, Bnd := by
            refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
            split_ifs with hij
            · exact hpair i j hij
            · exact hBnd0
        _ = m ^ 2 * Bnd := by simp; ring
    have hcard : ((Ico W (2 * W)).card : ℝ) = W := by
      rw [Nat.card_Ico]; push_cast [show 2 * W - W = W by omega]; ring
    calc (W : ℝ) / 2 ≤ W - m ^ 2 * Bnd := by
          have : (m : ℝ) ^ 2 * Bnd ≤ W / 2 := by simpa [Bnd] using hreach
          linarith
      _ ≤ W - ∑ J ∈ Ico W (2 * W), (∑ h ∈ range (2 ^ J), if good J h then (0 : ℝ) else 1) / 2 ^ J := by linarith
      _ = ∑ J ∈ Ico W (2 * W), (((range (2 ^ J)).filter (good J)).card : ℝ) / 2 ^ J := by
          simp only [hcount, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, mul_one]

end Collatz
