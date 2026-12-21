import CollatzLHard.Conditional
import CollatzLHard.Tracking

/-!
# Lemma 1: the assembly

The last paragraph of the proof of Lemma 1 ("Biasing one bit and imposing the count bounds"), for integer offsets.
A random start `J ∈ [W, 2W)` and the first `J` bits are drawn uniformly; if the exponents reached are *good* the next
`t + 1` bits get the density `1 − sgn(Σ λ_i f_i)`, and the remaining bits are fair.  `weighted_gain` computes the
weighted total of `Σ λ_i (u_i − L/2)` for one `J` exactly; `lemma1_core` combines it with Hoeffding's inequality for
every record (both tails) and the separation theorem.  Its hypotheses are the two inputs the draft proves
separately: the bound (6) for good exponents (`hη`) and "good exponents at `J` with probability at least 1/2"
(`hgood`), plus a numerical inequality that holds for large `w`.
-/

namespace Collatz

open Finset

/-! ## Both Hoeffding tails for one record -/

theorem ones_not {L : ℕ} (x : Fin L → Bool) : ones (fun i => !x i) = L - ones x := by
  simp only [ones]
  rw [eq_sub_iff_add_eq, ← sum_add_distrib]
  simp only [show ∀ b : Bool, ((if (!b) = true then (1 : ℝ) else 0) + if b = true then 1 else 0) = 1 by
    intro b; cases b <;> simp]
  simp

theorem card_un_eq (L a : ℕ) (b : ℤ) (p : ℝ → Prop) [DecidablePred p] :
    (univ.filter (fun n : Fin (2 ^ L) => p (un L (b + 3 ^ a * (n : ℤ))))).card =
      (univ.filter (fun x : Fin L → Bool => p (ones x))).card := by
  apply Finset.card_equiv (Equiv.ofBijective _ (pv_affine_bij L a b))
  intro n
  simp only [mem_filter, mem_univ, true_and, Equiv.ofBijective_apply]
  rw [un_eq_ones]

theorem odd_count_low (L a : ℕ) (b : ℤ) (hL : 0 < L) (c : ℝ) (hc : 0 ≤ c) :
    ((univ.filter (fun n : Fin (2 ^ L) => (un L (b + 3 ^ a * (n : ℤ)) : ℝ) ≤ L / 2 - c)).card : ℝ) ≤
      2 ^ L * Real.exp (-2 * c ^ 2 / L) := by
  rw [card_un_eq L a b (fun u => u ≤ (L : ℝ) / 2 - c)]
  have e : (univ.filter (fun x : Fin L → Bool => ones x ≤ (L : ℝ) / 2 - c)).card =
      (univ.filter (fun x : Fin L → Bool => (L : ℝ) / 2 + c ≤ ones x)).card := by
    apply Finset.card_equiv ⟨fun x i => !x i, fun x i => !x i, fun x => by simp, fun x => by simp⟩
    intro x
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_fn_mk, ones_not]
    constructor <;> intro h <;> linarith
  rw [e]; exact chernoff_count L hL c hc

theorem sum_range_ind (L a : ℕ) (b : ℤ) (p : ℝ → Prop) [DecidablePred p] :
    ∑ H ∈ range (2 ^ L), (if p (un L (b + 3 ^ a * (H : ℤ))) then (1 : ℝ) else 0) =
      (univ.filter (fun n : Fin (2 ^ L) => p (un L (b + 3 ^ a * (n : ℤ))))).card := by
  rw [Finset.sum_range (fun H => if p (un L (b + 3 ^ a * (H : ℤ))) then (1 : ℝ) else 0), Finset.sum_boole]

/-! ## Splitting the gain at time `J` -/

variable {m : ℕ} (b : Fin m → ℤ) (a : Fin m → ℕ) (l : Fin m → ℝ)

/-- The offsets at time `J`, given the first `J` bits `h`. -/
def Bs (J h : ℕ) : Fin m → ℤ := fun i => Tn J (b i + 3 ^ a i * (h : ℤ))

/-- The exponents at time `J`, given the first `J` bits `h`. -/
def As (J h : ℕ) : Fin m → ℕ := fun i => un J (b i + 3 ^ a i * (h : ℤ)) + a i

theorem gain_split (J M h : ℕ) (V : ℤ) :
    gain b a l (J + M) ((h : ℤ) + 2 ^ J * V) = gain b a l J h + gain (Bs b a J h) (As b a J h) l M V := by
  simp only [gain, Bs, As, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : b i + 3 ^ a i * ((h : ℤ) + 2 ^ J * V) = (b i + 3 ^ a i * (h : ℤ)) + 2 ^ J * (3 ^ a i * V) := by ring
  rw [un_add, e, un_shift, Tn_shift, pow_add, mul_assoc]
  push_cast; ring

/-- **Each `gain` averages to zero** (Terras). -/
theorem gain_mean (B : Fin m → ℤ) (A : Fin m → ℕ) (M : ℕ) :
    ∑ V ∈ range (2 ^ M), gain B A l M (V : ℤ) = 0 := by
  simp only [gain]
  rw [sum_comm]
  simp only [← mul_sum, terras_mean, mul_zero, sum_const_zero]

/-- The weights of the biased block total `2^(t+1+k)`. -/
theorem wt_total (B : Fin m → ℤ) (A : Fin m → ℕ) (t k : ℕ) :
    ∑ V ∈ range (2 ^ (t + 1 + k)), wt B A l t ((V % 2 ^ (t + 1) : ℕ) : ℤ) = 2 ^ (t + 1 + k) := by
  rw [pow_add, sum_range_mul_split]
  have hmod : ∀ r v : ℕ, v < 2 ^ (t + 1) → (v + 2 ^ (t + 1) * r) % 2 ^ (t + 1) = v := by
    intro r v hv; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  rw [sum_congr rfl fun r _ => sum_congr rfl fun v hv => by rw [hmod r v (mem_range.mp hv)]]
  have h1 : ∑ v ∈ range (2 ^ (t + 1)), wt B A l t (v : ℤ) = 2 ^ (t + 1) := by
    rw [sum_pair]
    have : ∀ v : ℕ, wt B A l t (v : ℤ) + wt B A l t (((v + 2 ^ t : ℕ)) : ℤ) = 2 := by
      intro v; push_cast; exact wt_pair B A l t v
    simp only [this, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  simp only [h1, sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-! ## The weighted total for one start `J` -/

/-- The density of the bits of `H` for start `J`: the biased block on bits `J … J+t` when the first `J` bits are good,
uniform otherwise. -/
noncomputable def wJ (good : ℕ → Prop) [DecidablePred good] (J t H : ℕ) : ℝ :=
  if good (H % 2 ^ J) then wt (Bs b a J (H % 2 ^ J)) (As b a J (H % 2 ^ J)) l t ((H / 2 ^ J % 2 ^ (t + 1) : ℕ) : ℤ)
  else 1

theorem wJ_nonneg (good : ℕ → Prop) [DecidablePred good] (J t H : ℕ) : 0 ≤ wJ b a l good J t H := by
  unfold wJ wt; split_ifs
  · unfold sgn; split_ifs <;> norm_num
  · norm_num

theorem wJ_le (good : ℕ → Prop) [DecidablePred good] (J t H : ℕ) : wJ b a l good J t H ≤ 2 := by
  unfold wJ wt; split_ifs
  · unfold sgn; split_ifs <;> norm_num
  · norm_num

theorem split_index (J h V : ℕ) (hh : h < 2 ^ J) :
    (h + 2 ^ J * V) % 2 ^ J = h ∧ (h + 2 ^ J * V) / 2 ^ J = V := by
  refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh], ?_⟩
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hh, zero_add]

/-- **The weighted total for one start.** -/
theorem weighted_gain (good : ℕ → Prop) [DecidablePred good] (J t k : ℕ) :
    ∑ H ∈ range (2 ^ (J + (t + 1 + k))), wJ b a l good J t H * gain b a l (J + (t + 1 + k)) H =
      2 ^ k * ∑ h ∈ (range (2 ^ J)).filter good,
        (1 / 2) * ∑ v ∈ range (2 ^ (t + 1)), |gfun (Bs b a J h) (As b a J h) l t v| := by
  rw [pow_add, sum_range_mul_split, sum_comm]
  have per : ∀ h ∈ range (2 ^ J), ∑ V ∈ range (2 ^ (t + 1 + k)),
      wJ b a l good J t (h + 2 ^ J * V) * gain b a l (J + (t + 1 + k)) ((h + 2 ^ J * V : ℕ) : ℤ) =
      2 ^ (t + 1 + k) * gain b a l J h + if good h then
        2 ^ k * ((1 / 2) * ∑ v ∈ range (2 ^ (t + 1)), |gfun (Bs b a J h) (As b a J h) l t v|) else 0 := by
    intro h hh
    have hh' := mem_range.mp hh
    have e : ∀ V : ℕ, wJ b a l good J t (h + 2 ^ J * V) * gain b a l (J + (t + 1 + k)) ((h + 2 ^ J * V : ℕ) : ℤ) =
        (if good h then wt (Bs b a J h) (As b a J h) l t ((V % 2 ^ (t + 1) : ℕ) : ℤ) else 1) *
          (gain b a l J h + gain (Bs b a J h) (As b a J h) l (t + 1 + k) (V : ℤ)) := by
      intro V
      obtain ⟨h1, h2⟩ := split_index J h V hh'
      rw [wJ, h1, h2, ← gain_split]; push_cast; rfl
    simp only [e, mul_add, sum_add_distrib]
    split_ifs with hg
    · rw [← sum_mul, wt_total, pow_add (2 : ℕ) (t + 1) k, sum_range_mul_split]
      have hmod : ∀ r v : ℕ, v < 2 ^ (t + 1) → (v + 2 ^ (t + 1) * r) % 2 ^ (t + 1) = v := by
        intro r v hv; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
      rw [sum_congr rfl fun r _ => sum_congr rfl fun v hv => by rw [hmod r v (mem_range.mp hv)]]
      have := cond_gain (Bs b a J h) (As b a J h) l t k
      push_cast at this ⊢
      rw [this]
    · simp only [one_mul, sum_const, card_range, nsmul_eq_mul, gain_mean, add_zero]
      push_cast; ring
  rw [sum_congr rfl per, sum_add_distrib, ← mul_sum, gain_mean, mul_zero, zero_add, sum_filter, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  split_ifs <;> simp

/-! ## The convex-hull statement -/

/-- The centred odd counts `(u_i(H) − L/2)_i` as a vector. -/
noncomputable def uvec (L H : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 _).symm (fun i => (un L (b i + 3 ^ a i * (H : ℤ)) : ℝ) - L / 2)

/-- The count bounds `0.4L ≤ u_i ≤ 0.6L` of Lemma 1. -/
def Permitted (L H : ℕ) : Prop :=
  ∀ i, (2 / 5 : ℝ) * L ≤ un L (b i + 3 ^ a i * (H : ℤ)) ∧ (un L (b i + 3 ^ a i * (H : ℤ)) : ℝ) ≤ (3 / 5 : ℝ) * L

noncomputable instance (L H : ℕ) : Decidable (Permitted b a L H) := by unfold Permitted; infer_instance

theorem inner_uvec (l' : EuclideanSpace ℝ (Fin m)) (L H : ℕ) :
    inner ℝ l' (uvec b a L H) = gain b a (fun i => l' i) L H := by
  simp [uvec, gain, PiLp.inner_apply, mul_comm]

theorem abs_gain_le (l' : EuclideanSpace ℝ (Fin m)) (hl : ‖l'‖ = 1) (L : ℕ) (V : ℤ) :
    |gain b a (fun i => l' i) L V| ≤ m * L / 2 := by
  unfold gain
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i : Fin m, |l' i * ((un L (b i + 3 ^ a i * V) : ℝ) - L / 2)| ≤ L / 2 := by
    intro i
    rw [abs_mul]
    have h1 : |l' i| ≤ 1 := by have := PiLp.norm_apply_le l' i; rwa [hl, Real.norm_eq_abs] at this
    have hu := un_le L (b i + 3 ^ a i * V)
    have h2 : |(un L (b i + 3 ^ a i * V) : ℝ) - L / 2| ≤ L / 2 := by
      rw [abs_le]; constructor <;> [skip; skip] <;>
        · have : ((un L (b i + 3 ^ a i * V) : ℕ) : ℝ) ≤ L := by exact_mod_cast hu
          have : (0 : ℝ) ≤ ((un L (b i + 3 ^ a i * V) : ℕ) : ℝ) := by positivity
          linarith
    calc |l' i| * _ ≤ 1 * (L / 2) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = L / 2 := one_mul _
  calc _ ≤ ∑ _i : Fin m, (L : ℝ) / 2 := sum_le_sum fun i _ => this i
    _ = m * L / 2 := by simp; ring

/-- The number of `H < 2^L` violating some count bound is at most `2m · 2^L e^(−L/50)`. -/
theorem card_violating (L : ℕ) (hL : 0 < L) :
    ∑ H ∈ range (2 ^ L), (if Permitted b a L H then (0 : ℝ) else 1) ≤ 2 * m * 2 ^ L * Real.exp (-(L : ℝ) / 50) := by
  classical
  have hpt : ∀ H, (if Permitted b a L H then (0 : ℝ) else 1) ≤
      ∑ i, ((if (un L (b i + 3 ^ a i * (H : ℤ)) : ℝ) ≤ L / 2 - L / 10 then 1 else 0) +
        (if (L : ℝ) / 2 + L / 10 ≤ un L (b i + 3 ^ a i * (H : ℤ)) then 1 else 0)) := by
    intro H
    have hnn : ∀ i : Fin m, (0 : ℝ) ≤ ((if (un L (b i + 3 ^ a i * (H : ℤ)) : ℝ) ≤ L / 2 - L / 10 then 1 else 0) +
        (if (L : ℝ) / 2 + L / 10 ≤ un L (b i + 3 ^ a i * (H : ℤ)) then 1 else 0)) := by
      intro i; split_ifs <;> norm_num
    split_ifs with hP
    · exact sum_nonneg fun i _ => hnn i
    · simp only [Permitted, not_forall] at hP
      obtain ⟨i, hi⟩ := hP
      refine le_trans ?_ (single_le_sum (fun j _ => hnn j) (mem_univ i))
      rcases not_and_or.mp hi with h | h
      · split_ifs with h1 h2 <;> norm_num; linarith [not_le.mp h]
      · split_ifs with h1 h2 <;> norm_num; linarith [not_le.mp h]
  have hexp : -2 * ((L : ℝ) / 10) ^ 2 / L = -(L : ℝ) / 50 := by
    have : (L : ℝ) ≠ 0 := by positivity
    field_simp; ring
  calc _ ≤ ∑ H ∈ range (2 ^ L), ∑ i, ((if (un L (b i + 3 ^ a i * (H : ℤ)) : ℝ) ≤ L / 2 - L / 10 then (1 : ℝ) else 0) +
        (if (L : ℝ) / 2 + L / 10 ≤ un L (b i + 3 ^ a i * (H : ℤ)) then 1 else 0)) := sum_le_sum fun H _ => hpt H
    _ = ∑ i, ((∑ H ∈ range (2 ^ L), if (un L (b i + 3 ^ a i * (H : ℤ)) : ℝ) ≤ L / 2 - L / 10 then (1 : ℝ) else 0) +
        ∑ H ∈ range (2 ^ L), if (L : ℝ) / 2 + L / 10 ≤ un L (b i + 3 ^ a i * (H : ℤ)) then (1 : ℝ) else 0) := by
        rw [sum_comm]; simp only [sum_add_distrib]
    _ ≤ ∑ _i : Fin m, (2 ^ L * Real.exp (-(L : ℝ) / 50) + 2 ^ L * Real.exp (-(L : ℝ) / 50)) := by
        refine sum_le_sum fun i _ => add_le_add ?_ ?_
        · rw [sum_range_ind L (a i) (b i) (fun u => u ≤ (L : ℝ) / 2 - L / 10), ← hexp]
          exact odd_count_low L (a i) (b i) hL _ (by positivity)
        · rw [sum_range_ind L (a i) (b i) (fun u => (L : ℝ) / 2 + L / 10 ≤ u), ← hexp]
          exact odd_count_tail L (a i) (b i) hL _ (by positivity)
    _ = 2 * m * 2 ^ L * Real.exp (-(L : ℝ) / 50) := by simp; ring

/-- **Lemma 1, assembled** (for integer offsets).  Suppose every start `J ∈ [W, 2W)` leaves room for the biased block
(`J + t + 1 ≤ L`), the bound (6) holds at good exponents with constant `η` (`hη`), good exponents occur at a random
start with probability at least `1/2` (`hgood`), and `2ρ + 2m²L e^(−L/50) < η/4`.  Then the closed ball of radius `ρ`
lies in the convex hull of the vectors `(u_i(H) − L/2)_i` over the residues `H < 2^L` obeying the count bounds. -/
theorem lemma1_core (hm : 0 < m) (W t L : ℕ) (hW : 0 < W) (hL0 : 0 < L)
    (hL : ∀ J ∈ Ico W (2 * W), J + (t + 1) ≤ L)
    (good : ℕ → ℕ → Prop) [∀ J, DecidablePred (good J)] (η ρ : ℝ) (hρ : 0 ≤ ρ)
    (hη : ∀ l' : EuclideanSpace ℝ (Fin m), ‖l'‖ = 1 → ∀ J ∈ Ico W (2 * W), ∀ h ∈ (range (2 ^ J)).filter (good J),
      η * 2 ^ (t + 1) ≤ ∑ v ∈ range (2 ^ (t + 1)), |gfun (Bs b a J h) (As b a J h) (fun i => l' i) t v|)
    (hgood : (W : ℝ) / 2 ≤ ∑ J ∈ Ico W (2 * W), (((range (2 ^ J)).filter (good J)).card : ℝ) / 2 ^ J)
    (hnum : 2 * ρ + 2 * m ^ 2 * L * Real.exp (-(L : ℝ) / 50) < η / 4) :
    Metric.closedBall 0 ρ ⊆ convexHull ℝ (uvec b a L '' {H | H < 2 ^ L ∧ Permitted b a L H}) := by
  have hη0 : 0 ≤ η := by
    have : 0 ≤ 2 * (m : ℝ) ^ 2 * L * Real.exp (-(L : ℝ) / 50) := by positivity
    linarith
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have main : ∀ l' : EuclideanSpace ℝ (Fin m), ‖l'‖ = 1 →
      ∃ u ∈ uvec b a L '' {H | H < 2 ^ L ∧ Permitted b a L H}, ρ ≤ inner ℝ l' u := by
    intro l' hl
    by_contra hcon
    push Not at hcon
    set lf : Fin m → ℝ := fun i => l' i
    set G : ℕ → ℝ := fun H => gain b a lf L H with hGdef
    have hG : ∀ H < 2 ^ L, Permitted b a L H → G H ≤ ρ := by
      intro H hH hP
      have := hcon (uvec b a L H) ⟨H, ⟨hH, hP⟩, rfl⟩
      rw [inner_uvec] at this; exact this.le
    have hGb : ∀ H, |G H| ≤ m * L / 2 := fun H => abs_gain_le b a l' hl L H
    set ω : ℕ → ℝ := fun H => ∑ J ∈ Ico W (2 * W), wJ b a lf (good J) J t H with hωdef
    have hω0 : ∀ H, 0 ≤ ω H := fun H => sum_nonneg fun J _ => wJ_nonneg b a lf _ J t H
    have hω2 : ∀ H, ω H ≤ 2 * W := by
      intro H
      calc ω H ≤ ∑ _J ∈ Ico W (2 * W), (2 : ℝ) := sum_le_sum fun J _ => wJ_le b a lf _ J t H
        _ = 2 * W := by simp [Nat.card_Ico]; rw [show 2 * W - W = W by omega]; ring
    -- the lower bound
    have hlow : η / 4 * W * 2 ^ L ≤ ∑ H ∈ range (2 ^ L), ω H * G H := by
      have hJ : ∀ J ∈ Ico W (2 * W), η / 2 * 2 ^ L * ((((range (2 ^ J)).filter (good J)).card : ℝ) / 2 ^ J) ≤
          ∑ H ∈ range (2 ^ L), wJ b a lf (good J) J t H * G H := by
        intro J hJ
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hL J hJ)
        have hk' : L = J + (t + 1 + k) := by omega
        simp only [hGdef]
        rw [hk', weighted_gain]
        have hs : ∑ h ∈ (range (2 ^ J)).filter (good J), (1 / 2 : ℝ) * (η * 2 ^ (t + 1)) ≤
            ∑ h ∈ (range (2 ^ J)).filter (good J),
              (1 / 2) * ∑ v ∈ range (2 ^ (t + 1)), |gfun (Bs b a J h) (As b a J h) lf t v| :=
          sum_le_sum fun h hh => by have := hη l' hl J hJ h hh; linarith
        rw [sum_const, nsmul_eq_mul] at hs
        have h2J : (0 : ℝ) < 2 ^ J := by positivity
        calc η / 2 * 2 ^ (J + (t + 1 + k)) * ((((range (2 ^ J)).filter (good J)).card : ℝ) / 2 ^ J)
            = 2 ^ k * ((((range (2 ^ J)).filter (good J)).card : ℝ) * (1 / 2 * (η * 2 ^ (t + 1)))) := by
              rw [pow_add, pow_add, pow_add]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
      calc η / 4 * W * 2 ^ L = η / 2 * 2 ^ L * ((W : ℝ) / 2) := by ring
        _ ≤ η / 2 * 2 ^ L * ∑ J ∈ Ico W (2 * W), (((range (2 ^ J)).filter (good J)).card : ℝ) / 2 ^ J :=
            mul_le_mul_of_nonneg_left hgood (by positivity)
        _ = ∑ J ∈ Ico W (2 * W), η / 2 * 2 ^ L * ((((range (2 ^ J)).filter (good J)).card : ℝ) / 2 ^ J) := by
            rw [mul_sum]
        _ ≤ ∑ J ∈ Ico W (2 * W), ∑ H ∈ range (2 ^ L), wJ b a lf (good J) J t H * G H := sum_le_sum hJ
        _ = ∑ H ∈ range (2 ^ L), ω H * G H := by rw [sum_comm]; simp only [hωdef, sum_mul]
    -- the upper bound
    have hpt : ∀ H ∈ range (2 ^ L), ω H * G H ≤ 2 * W * ρ + W * m * L * (if Permitted b a L H then 0 else 1) := by
      intro H hH
      have hH' := mem_range.mp hH
      split_ifs with hP
      · have := mul_le_mul_of_nonneg_left (hG H hH' hP) (hω0 H)
        have := mul_le_mul_of_nonneg_right (hω2 H) hρ
        linarith
      · have h1 : ω H * G H ≤ ω H * |G H| := mul_le_mul_of_nonneg_left (le_abs_self _) (hω0 H)
        have h2 : ω H * |G H| ≤ 2 * W * (m * L / 2) :=
          mul_le_mul (hω2 H) (hGb H) (abs_nonneg _) (by positivity)
        have : 0 ≤ 2 * (W : ℝ) * ρ := by positivity
        nlinarith
    have hup : ∑ H ∈ range (2 ^ L), ω H * G H ≤
        2 * W * ρ * 2 ^ L + W * m * L * (2 * m * 2 ^ L * Real.exp (-(L : ℝ) / 50)) := by
      calc _ ≤ ∑ H ∈ range (2 ^ L), (2 * W * ρ + W * m * L * (if Permitted b a L H then (0 : ℝ) else 1)) :=
            sum_le_sum hpt
        _ = 2 * W * ρ * 2 ^ L + W * m * L * ∑ H ∈ range (2 ^ L), (if Permitted b a L H then (0 : ℝ) else 1) := by
            rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]; push_cast; ring
        _ ≤ _ := by
            gcongr
            exact card_violating b a L hL0
    have h2L : (0 : ℝ) < 2 ^ L := by positivity
    have := hlow.trans hup
    have key : W * 2 ^ L * (η / 4) ≤ W * 2 ^ L * (2 * ρ + 2 * m ^ 2 * L * Real.exp (-(L : ℝ) / 50)) := by
      nlinarith
    have := le_of_mul_le_mul_left key (by positivity)
    linarith
  have hfin : {H | H < 2 ^ L ∧ Permitted b a L H}.Finite :=
    (Set.finite_Iio (2 ^ L)).subset fun H (hH : H < 2 ^ L ∧ Permitted b a L H) => (hH.1 : H ∈ Set.Iio (2 ^ L))
  refine ball_subset_convexHull (hfin.image _) ?_ main
  obtain ⟨u, hu, _⟩ := main (EuclideanSpace.single ⟨0, hm⟩ 1) (by simp)
  exact ⟨u, hu⟩

end Collatz
