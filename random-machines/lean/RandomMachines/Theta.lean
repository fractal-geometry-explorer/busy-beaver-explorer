import RandomMachines.Coupling
import RandomMachines.Reachability

/-!
# The constant `θ ≈ 0.797` and the reachability ceiling

`θ` is the unique positive solution of `θ = 1 - e^{-2θ}`.  It is the limiting
fraction of states reachable from the start in a random digraph where every
state has two uniformly random out-arrows (the transition graph of a random
table).  We prove:

* `θ` exists, is unique among positive reals, and `0.796 < θ < 0.798`;
* `e^{-2θ} = 1 - θ ∈ (0.202, 0.204)`, and `e^{-θ/2} > 0.67`.

The random-graph limit itself is **not** proved here.  It is stated as the
hypothesis `ReachabilityLimit`, and `undecidable_share_le` derives the ceiling
from it together with the (proved) soundness of the certificate.
-/

namespace RandomMachines

open Real Filter Topology

/-- `g x = 1 - e^{-2x} - x`; `θ` is its positive root. -/
noncomputable def thetaFun (x : ℝ) : ℝ := 1 - exp (-2 * x) - x

lemma exp_neg_two_mul (x : ℝ) : exp (-2 * x) = (exp x ^ 2)⁻¹ := by
  rw [show -2 * x = -(x + x) by ring, exp_neg, exp_add, sq]

lemma exp_0796_lower : (2.21405 : ℝ) < exp 0.796 := by
  have h := Real.sum_le_exp_of_nonneg (x := (0.796 : ℝ)) (by norm_num) 10
  refine lt_of_lt_of_le ?_ h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma exp_0798_upper : exp 0.798 < (2.22497 : ℝ) := by
  have h := Real.exp_bound' (x := (0.798 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  refine lt_of_le_of_lt h ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma exp_0399_upper : exp 0.399 < (1.4925 : ℝ) := by
  have h := Real.exp_bound' (x := (0.399 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  refine lt_of_le_of_lt h ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma thetaFun_0796_pos : 0 < thetaFun 0.796 := by
  have h := exp_0796_lower
  have h2 : (2.21405 : ℝ) ^ 2 < exp 0.796 ^ 2 := by gcongr
  have h3 : (exp 0.796 ^ 2)⁻¹ < ((2.21405 : ℝ) ^ 2)⁻¹ := by
    apply inv_strictAnti₀ (by positivity) h2
  rw [thetaFun, exp_neg_two_mul]
  norm_num at h3 ⊢
  linarith

lemma thetaFun_0798_neg : thetaFun 0.798 < 0 := by
  have h := exp_0798_upper
  have h2 : exp 0.798 ^ 2 < (2.22497 : ℝ) ^ 2 := by gcongr
  have h3 : ((2.22497 : ℝ) ^ 2)⁻¹ < (exp 0.798 ^ 2)⁻¹ := by
    apply inv_strictAnti₀ (by positivity) h2
  rw [thetaFun, exp_neg_two_mul]
  norm_num at h3 ⊢
  linarith

lemma continuous_thetaFun : Continuous thetaFun := by
  unfold thetaFun; fun_prop

/-- Strict convexity of `x ↦ e^{-2x}`, from that of `exp`. -/
lemma exp_neg_two_mul_strict_convex {x y a b : ℝ} (hxy : x ≠ y) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    exp (-2 * (a * x + b * y)) < a * exp (-2 * x) + b * exp (-2 * y) := by
  have h := strictConvexOn_exp.2 (Set.mem_univ (-2 * x)) (Set.mem_univ (-2 * y))
    (by intro h; apply hxy; linarith) ha hb hab
  simp only [smul_eq_mul] at h
  convert h using 2
  ring

/-- `g` has at most one positive root. -/
lemma thetaFun_root_unique {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hga : thetaFun a = 0)
    (hgb : thetaFun b = 0) : a = b := by
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hb ha hgb hga (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  set t := a / b
  have ht0 : 0 < t := div_pos ha hb
  have ht1 : t < 1 := (div_lt_one hb).2 hlt
  have hconv := exp_neg_two_mul_strict_convex (x := b) (y := 0) hb.ne' ht0 (by linarith)
    (by ring : t + (1 - t) = 1)
  have hat : t * b + (1 - t) * 0 = a := by
    simp only [mul_zero, add_zero, t]; field_simp
  rw [hat] at hconv
  simp only [mul_zero, exp_zero, mul_one] at hconv
  unfold thetaFun at hga hgb
  have : exp (-2 * b) = 1 - b := by linarith
  rw [this] at hconv
  have : t * b = a := by simp only [t]; field_simp
  nlinarith

lemma exists_theta : ∃ θ : ℝ, 0.796 < θ ∧ θ < 0.798 ∧ thetaFun θ = 0 := by
  have h := intermediate_value_Icc' (show (0.796 : ℝ) ≤ 0.798 by norm_num)
    continuous_thetaFun.continuousOn
  obtain ⟨θ, ⟨h1, h2⟩, hθ⟩ := h ⟨thetaFun_0798_neg.le, thetaFun_0796_pos.le⟩
  refine ⟨θ, lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_, hθ⟩
  · rintro rfl; exact thetaFun_0796_pos.ne' hθ
  · rintro rfl; exact thetaFun_0798_neg.ne hθ

/-- `θ ≈ 0.797`, the positive solution of `θ = 1 - e^{-2θ}`. -/
noncomputable def theta : ℝ := Classical.choose exists_theta

lemma theta_gt : 0.796 < theta := (Classical.choose_spec exists_theta).1
lemma theta_lt : theta < 0.798 := (Classical.choose_spec exists_theta).2.1
lemma theta_pos : 0 < theta := lt_trans (by norm_num) theta_gt

/-- `θ = 1 - e^{-2θ}`. -/
theorem theta_eq : theta = 1 - exp (-2 * theta) := by
  have := (Classical.choose_spec exists_theta).2.2
  unfold thetaFun at this
  change 1 - exp (-2 * theta) - theta = 0 at this
  linarith

/-- `θ` is the only positive solution of `x = 1 - e^{-2x}`. -/
theorem theta_unique {x : ℝ} (hx : 0 < x) (h : x = 1 - exp (-2 * x)) : x = theta := by
  refine thetaFun_root_unique hx theta_pos ?_ (Classical.choose_spec exists_theta).2.2
  unfold thetaFun; linarith

/-- The unreachable share in the one-halt and Busy Beaver models:
`1 - θ = e^{-2θ} ∈ (0.202, 0.204)`. -/
theorem one_sub_theta_bounds : 0.202 < 1 - theta ∧ 1 - theta < 0.204 ∧
    1 - theta = exp (-2 * theta) := by
  refine ⟨by linarith [theta_lt], by linarith [theta_gt], ?_⟩
  linarith [theta_eq]

/-- The unreachable share in the independent-halts model, `e^{-θ/2} > 0.67`. -/
theorem exp_neg_half_theta_gt : 0.67 < exp (-theta / 2) := by
  have h1 : exp (-0.399) ≤ exp (-theta / 2) := exp_le_exp.2 (by linarith [theta_lt])
  have h2 : exp (-0.399) = (exp 0.399)⁻¹ := exp_neg _
  have h3 : (1.4925 : ℝ)⁻¹ < (exp 0.399)⁻¹ := inv_strictAnti₀ (exp_pos _) exp_0399_upper
  norm_num at h3
  linarith

/-! ## The reachability ceiling, from the random-graph limit -/

/-- The share of one-halt machines (on `n + 1` states) that carry the reachability
certificate. -/
noncomputable def certShare (n : ℕ) : ℝ :=
  (Nat.card {x : OneHalt (n + 1) // x.toTable.HaltsUnreachable} : ℝ) /
    Nat.card (OneHalt (n + 1))

/-- **Hypothesis (standard random-graph fact, not proved here).**  With exactly one
halting transition, the halting key lies at an unreachable state with probability
tending to `1 - θ`.  Equivalently, the reachable set of a random 2-out digraph
has expected size `θ n + o(n)` (Karp 1990-style exploration argument). -/
def ReachabilityLimit : Prop := Tendsto certShare atTop (𝓝 (1 - theta))

/-- The share of one-halt machines that neither halt nor carry the certificate:
an upper bound on the share whose halting is independent of ZFC. -/
noncomputable def openShare (n : ℕ) : ℝ :=
  (Nat.card {x : OneHalt (n + 1) // ¬ x.toTable.Halts ∧ ¬ x.toTable.HaltsUnreachable} : ℝ) /
    Nat.card (OneHalt (n + 1))

lemma openShare_le (n : ℕ) : openShare n ≤ 1 - certShare n := by
  classical
  have hpos : (0 : ℝ) < Nat.card (OneHalt (n + 1)) := by
    exact_mod_cast Nat.card_pos
  unfold openShare certShare
  rw [one_sub_div hpos.ne', div_le_div_iff_of_pos_right hpos]
  have : Nat.card {x : OneHalt (n + 1) // ¬ x.toTable.Halts ∧ ¬ x.toTable.HaltsUnreachable} +
      Nat.card {x : OneHalt (n + 1) // x.toTable.HaltsUnreachable} ≤
        Nat.card (OneHalt (n + 1)) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_univ _
    · rw [Finset.disjoint_filter]; tauto
  have h' : (Nat.card {x : OneHalt (n + 1) // ¬ x.toTable.Halts ∧ ¬ x.toTable.HaltsUnreachable}
      : ℝ) + Nat.card {x : OneHalt (n + 1) // x.toTable.HaltsUnreachable} ≤
        Nat.card (OneHalt (n + 1)) := by exact_mod_cast this
  linarith

/-- Every certified machine provably never halts (soundness, proved), so a machine
whose halting is independent of ZFC is in `openShare`. -/
theorem certified_not_halts {n : ℕ} (x : OneHalt (n + 1))
    (h : x.toTable.HaltsUnreachable) : ¬ x.toTable.Halts :=
  Table.not_halts_of_haltsUnreachable h

/-- **Reachability ceiling.**  Given the random-graph limit, for all large `n` at
most 79.8% of one-halt machines are neither halting nor certified non-halting;
in the limit the bound is `θ ≈ 0.797`. -/
theorem undecidable_share_le (h : ReachabilityLimit) :
    ∀ᶠ n in atTop, openShare n < 0.798 := by
  have hlim : Tendsto (fun n => 1 - certShare n) atTop (𝓝 theta) := by
    have := h.const_sub 1
    simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds theta_lt)] with n hn
  exact lt_of_le_of_lt (openShare_le n) hn

end RandomMachines
