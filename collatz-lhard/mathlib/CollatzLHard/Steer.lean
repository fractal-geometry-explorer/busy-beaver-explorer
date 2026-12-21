import CollatzLHard.RecordList
import CollatzLHard.Lemma1Adic
import CollatzLHard.Tracking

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
    ∃ K : ℕ, ∀ C : ℕ, ∃ w0 : ℕ, ∀ w, w0 ≤ w → Steering (Lw K w) (1 / (w : ℝ) ^ 4) w C := by
  obtain ⟨K, hK⟩ := lemma1_adic C0 hC0 hcoal
  exact ⟨K, fun C => by obtain ⟨w0, h⟩ := hK C; exact ⟨w0, fun w hw => fun b a c h1 h2 h3 h4 => h w hw b a c h1 h2 h3 h4⟩⟩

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
