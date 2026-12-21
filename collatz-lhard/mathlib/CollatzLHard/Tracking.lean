import Mathlib

/-!
# Section 4.1: following a path, and the convex-hull form of Lemma 1

Everything here is about vectors only; the Collatz map does not appear.  Lemma 1 of the draft gives, for every unit
direction `λ`, an admissible increment `u` (a vector of centred odd counts) with `⟪λ, u⟫ ≥ ρ`.

* `ball_subset_convexHull`: that is the same as the closed ball of radius `ρ` lying in the convex hull of the
  admissible increments (the last sentence of the proof of Lemma 1, by separation of convex sets), and
  `exists_inner_le_of_ball_subset` is the way back.
* `track_step`: one chunk of path tracking: `‖e + z − v‖² ≤ ‖e‖² − ρ‖e‖ + ‖z − v‖²` when `⟪e, z⟫ ≤ −ρ‖e‖` and the
  target moves by `‖v‖ ≤ ρ/4`.
* `bounded_of_drift`: a sequence of norms with `r'² ≤ r² − ρ r + c` and `r' ≤ r + δ` that starts below `c/ρ + δ`
  stays below it.
* `path_tracking`: Section 4.1.  If at every chunk an increment as in Lemma 1 can be chosen, with `‖z − v‖² ≤ c`,
  `‖z − v‖ ≤ δ`, the error from any target path moving at speed `ρ/4` stays at most `c/ρ + δ` forever.
* `interval_dist_sq_le`: the one-dimensional fact used for the `V`-recursion of Section 5, Step 3.
-/

namespace Collatz

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 1, convex-hull form.**  If every unit direction has an increment in `S` with `⟪λ, u⟫ ≥ ρ`, then the
closed ball of radius `ρ` about zero lies in the convex hull of `S` (finite and nonempty). -/
theorem ball_subset_convexHull [CompleteSpace E] {S : Set E} (hS : S.Finite) (hne : S.Nonempty) {ρ : ℝ}
    (h : ∀ l : E, ‖l‖ = 1 → ∃ u ∈ S, ρ ≤ ⟪l, u⟫) : Metric.closedBall 0 ρ ⊆ convexHull ℝ S := by
  intro p hp
  by_contra hpS
  obtain ⟨f, a, hf1, hf2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
    ((hS.isCompact_convexHull (𝕜 := ℝ)).isClosed) hpS
  set l : E := (InnerProductSpace.toDual ℝ E).symm f with hl
  have hlf : ∀ y, ⟪l, y⟫ = f y := fun y => by
    rw [hl, InnerProductSpace.toDual_symm_apply]
  have hp' : ‖p‖ ≤ ρ := by simpa using hp
  have hfp : f p ≤ ‖l‖ * ρ := by
    rw [← hlf]
    calc ⟪l, p⟫ ≤ ‖l‖ * ‖p‖ := real_inner_le_norm l p
      _ ≤ ‖l‖ * ρ := mul_le_mul_of_nonneg_left hp' (norm_nonneg l)
  obtain ⟨u, hu, hlu⟩ : ∃ u ∈ S, ‖l‖ * ρ ≤ ⟪l, u⟫ := by
    by_cases hl0 : l = 0
    · obtain ⟨u, hu⟩ := hne
      exact ⟨u, hu, by simp [hl0]⟩
    · have hn : ‖l‖ ≠ 0 := norm_ne_zero_iff.mpr hl0
      obtain ⟨u, hu, hρ⟩ := h (‖l‖⁻¹ • l) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      refine ⟨u, hu, ?_⟩
      rw [real_inner_smul_left] at hρ
      have hpos : 0 < ‖l‖ := lt_of_le_of_ne (norm_nonneg l) (Ne.symm hn)
      have := mul_le_mul_of_nonneg_left hρ hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn, one_mul] at this
  have h1 := hf1 u (subset_convexHull ℝ S hu)
  rw [hlf] at hlu
  linarith

/-- The way back: a ball of radius `ρ` in the convex hull gives, for every direction `e`, an increment `z ∈ S` with
`⟪e, z⟫ ≤ −ρ‖e‖`. -/
theorem exists_inner_le_of_ball_subset {S : Set E} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : Metric.closedBall 0 ρ ⊆ convexHull ℝ S) (e : E) : ∃ z ∈ S, ⟪e, z⟫ ≤ -(ρ * ‖e‖) := by
  by_cases he : e = 0
  · obtain ⟨z, hz⟩ := (convexHull_nonempty_iff.mp ⟨0, hb (Metric.mem_closedBall_self hρ)⟩)
    exact ⟨z, hz, by simp [he]⟩
  have hn : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  set p : E := (-(ρ / ‖e‖)) • e
  have hp : p ∈ convexHull ℝ S := hb (by
    simp only [Metric.mem_closedBall, dist_zero_right, p, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_div, abs_of_nonneg hρ, abs_norm]
    rw [div_mul_cancel₀ _ hn])
  have hconc : ConcaveOn ℝ (convexHull ℝ S) (fun y => ⟪e, y⟫) :=
    (innerSL ℝ e).toLinearMap.concaveOn (convex_convexHull ℝ S)
  obtain ⟨z, hz, hle⟩ := hconc.exists_le_of_mem_convexHull (subset_convexHull ℝ S) hp
  refine ⟨z, hz, ?_⟩
  have : ⟪e, p⟫ = -(ρ * ‖e‖) := by
    simp only [p, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  simp only [this] at hle
  linarith

/-- **One chunk of path tracking.** -/
theorem track_step {e z v : E} {ρ : ℝ} (hρ : 0 ≤ ρ) (hz : ⟪e, z⟫ ≤ -(ρ * ‖e‖)) (hv : ‖v‖ ≤ ρ / 4) :
    ‖e + (z - v)‖ ^ 2 ≤ ‖e‖ ^ 2 - ρ * ‖e‖ + ‖z - v‖ ^ 2 := by
  rw [norm_add_sq_real, inner_sub_right]
  have : ⟪e, v⟫ ≥ -(‖e‖ * (ρ / 4)) := by
    have := abs_real_inner_le_norm e v
    have := mul_le_mul_of_nonneg_left hv (norm_nonneg e)
    rw [abs_le] at *; linarith [this]
  nlinarith [mul_nonneg hρ (norm_nonneg e)]

/-- **Drift bound.**  If `r_{n+1}² ≤ r_n² − ρ r_n + c` and `r_{n+1} ≤ r_n + δ`, with `ρ > 0`, then a start at most
`c/ρ + δ` keeps every `r_n` at most `c/ρ + δ`. -/
theorem bounded_of_drift {r : ℕ → ℝ} {ρ c δ : ℝ} (hρ : 0 < ρ) (hr : ∀ n, 0 ≤ r n)
    (h1 : ∀ n, r (n + 1) ^ 2 ≤ r n ^ 2 - ρ * r n + c) (h2 : ∀ n, r (n + 1) ≤ r n + δ)
    (h0 : r 0 ≤ c / ρ + δ) : ∀ n, r n ≤ c / ρ + δ := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    by_cases hc : c / ρ ≤ r n
    · have : c ≤ ρ * r n := by rwa [div_le_iff₀ hρ, mul_comm] at hc
      have hsq : r (n + 1) ^ 2 ≤ r n ^ 2 := by linarith [h1 n]
      have := pow_le_pow_iff_left₀ (hr (n + 1)) (hr n) (two_ne_zero) |>.mp hsq
      linarith
    · push Not at hc; linarith [h2 n]

/-- **Section 4.1: following a path.**  Let the target move by `v n` with `‖v n‖ ≤ ρ/4`, and let the actual position
move by `z n`.  If each `z n` is chosen against the current error `e n` as Lemma 1 allows
(`⟪e n, z n⟫ ≤ −ρ‖e n‖`), and `‖z n − v n‖² ≤ c`, `‖z n − v n‖ ≤ δ`, then from zero error the error stays at most
`c/ρ + δ` at every chunk. -/
theorem path_tracking {e z v : ℕ → E} {ρ c δ : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (he0 : e 0 = 0) (hstep : ∀ n, e (n + 1) = e n + (z n - v n))
    (hv : ∀ n, ‖v n‖ ≤ ρ / 4) (hz : ∀ n, ⟪e n, z n⟫ ≤ -(ρ * ‖e n‖))
    (hc : ∀ n, ‖z n - v n‖ ^ 2 ≤ c) (hd : ∀ n, ‖z n - v n‖ ≤ δ) :
    ∀ n, ‖e n‖ ≤ c / ρ + δ := by
  have hc0 : 0 ≤ c := le_trans (sq_nonneg _) (hc 0)
  apply bounded_of_drift hρ (fun n => norm_nonneg _)
  · intro n; rw [hstep]; linarith [track_step hρ.le (hz n) (hv n), hc n]
  · intro n; rw [hstep]; linarith [norm_add_le (e n) (z n - v n), hd n]
  · rw [he0, norm_zero]; positivity

/-- The fact behind the `V`-recursion of Section 5, Step 3: the squared distance from `d + Δ` to an interval is at
most the squared distance from `d + Δ` to the point of the interval nearest `d`. -/
theorem interval_dist_sq_le {a b d Δ : ℝ} (hab : a ≤ b) :
    (d + Δ - max a (min b (d + Δ))) ^ 2 ≤ (d - max a (min b d) + Δ) ^ 2 := by
  rcases le_total d a with h1 | h1 <;> rcases le_total d b with h2 | h2 <;>
    rcases le_total (d + Δ) a with h3 | h3 <;> rcases le_total (d + Δ) b with h4 | h4 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;> nlinarith

end Collatz
