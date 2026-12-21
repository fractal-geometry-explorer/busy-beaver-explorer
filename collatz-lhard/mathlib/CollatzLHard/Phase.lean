import CollatzLHard.Hold

/-!
# Steering phases: interpolate linearly, then hold (Steps 1 and 5 of Proposition 1)

`lpath τA τB N n` moves linearly from `τA` to `τB` in `N` chunks and then stays at `τB`.  Linear interpolation
keeps the order and the gaps of two increasing configurations, and stays in any window containing both.

`phase`: from a list whose exponents are within `E` of `τA`, a program of `N + N_h` steering chunks brings them
within `E` of `τB` (every chunk satisfies the count bounds), and the additive terms contract to
`β / 2^(N + N_h) + 2 (3/2)^L`.
-/

namespace Collatz.Adic

open Finset

abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)

noncomputable def lpath {m : ℕ} (τA τB : Vec m) (N : ℕ) (n : ℕ) : Vec m :=
  τA + (((min n N : ℕ) : ℝ) / N) • (τB - τA)

theorem lpath_apply {m : ℕ} (τA τB : Vec m) (N n : ℕ) (i : Fin m) :
    lpath τA τB N n i = τA i + (((min n N : ℕ) : ℝ) / N) * (τB i - τA i) := by
  simp [lpath]

theorem lpath_theta (N n : ℕ) (hN : 0 < N) :
    0 ≤ (((min n N : ℕ) : ℝ) / N) ∧ (((min n N : ℕ) : ℝ) / N) ≤ 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hN']; exact_mod_cast min_le_right n N

theorem lpath_end {m : ℕ} (τA τB : Vec m) (N n : ℕ) (hN : 0 < N) (hn : N ≤ n) : lpath τA τB N n = τB := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [lpath, min_eq_right hn, div_self hN']

theorem lpath_zero {m : ℕ} (τA τB : Vec m) (N : ℕ) : lpath τA τB N 0 = τA := by simp [lpath]

theorem lpath_step {m : ℕ} (τA τB : Vec m) (N n : ℕ) (hN : 0 < N) :
    ‖lpath τA τB N (n + 1) - lpath τA τB N n‖ ≤ ‖τB - τA‖ / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : lpath τA τB N (n + 1) - lpath τA τB N n =
      ((((min (n + 1) N : ℕ) : ℝ) - ((min n N : ℕ) : ℝ)) / N) • (τB - τA) := by
    simp only [lpath]; rw [sub_div, sub_smul]; abel
  rw [e, norm_smul, Real.norm_eq_abs, div_eq_mul_inv, div_eq_mul_inv, mul_comm (‖τB - τA‖)]
  gcongr
  rw [abs_mul, abs_of_pos (inv_pos.mpr hN')]
  have : |(((min (n + 1) N : ℕ) : ℝ) - ((min n N : ℕ) : ℝ))| ≤ 1 := by
    rcases lt_or_ge n N with h | h
    · rw [min_eq_left (by omega : n + 1 ≤ N), min_eq_left h.le]; push_cast; simp
    · rw [min_eq_right (by omega : N ≤ n + 1), min_eq_right h]; simp
  nlinarith [inv_pos.mpr hN']

theorem lpath_gap {m : ℕ} (τA τB : Vec m) (N n : ℕ) (hN : 0 < N) (i j : Fin m) (g : ℝ)
    (hA : g < τA j - τA i) (hB : g < τB j - τB i) : g < lpath τA τB N n j - lpath τA τB N n i := by
  rw [lpath_apply, lpath_apply]
  obtain ⟨h0, h1⟩ := lpath_theta N n hN
  set θ := (((min n N : ℕ) : ℝ) / N)
  set μ := min (τA j - τA i - g) (τB j - τB i - g)
  have hμ : 0 < μ := lt_min (by linarith) (by linarith)
  have k1 := mul_le_mul_of_nonneg_left (min_le_left (τA j - τA i - g) (τB j - τB i - g)) (sub_nonneg.2 h1)
  have k2 := mul_le_mul_of_nonneg_left (min_le_right (τA j - τA i - g) (τB j - τB i - g)) h0
  nlinarith

theorem lpath_win {m : ℕ} (τA τB : Vec m) (N n : ℕ) (hN : 0 < N) (i : Fin m) (lo hi : ℝ)
    (hA : lo ≤ τA i ∧ τA i ≤ hi) (hB : lo ≤ τB i ∧ τB i ≤ hi) :
    lo ≤ lpath τA τB N n i ∧ lpath τA τB N n i ≤ hi := by
  rw [lpath_apply]
  obtain ⟨h0, h1⟩ := lpath_theta N n hN
  set θ := (((min n N : ℕ) : ℝ) / N)
  constructor <;> nlinarith [hA.1, hA.2, hB.1, hB.2]

/-- A sequence of chunks is a program. -/
theorem seq_to_program {L : ℕ} {s : ℤ} {m : ℕ} : ∀ (N : ℕ) (x : ℕ → (Fin m → Rec)),
    (∀ n < N, ∃ r : Z2, x (n + 1) = chunkList L s r (x n)) →
    ∃ P : List Chunk, P.length = N ∧ (∀ ch ∈ P, ch.1 = L ∧ ch.2.1 = s) ∧ runList P (x 0) = x N := by
  intro N
  induction N with
  | zero => intro x _; exact ⟨[], rfl, by simp, rfl⟩
  | succ N ih =>
    intro x hx
    obtain ⟨r, hr⟩ := hx 0 (by omega)
    obtain ⟨P, hl, hP, hrun⟩ := ih (fun n => x (n + 1)) (fun n hn => hx (n + 1) (by omega))
    refine ⟨(L, s, r) :: P, by simp [hl], ?_, ?_⟩
    · intro ch hch
      rcases List.mem_cons.mp hch with rfl | h
      · simp
      · exact hP ch h
    · rw [runList_cons]; simp only at hrun ⊢; rw [← hr]; exact hrun

theorem len_const (L : ℕ) : ∀ (P : List Chunk), (∀ ch ∈ P, ch.1 = L) → len P = P.length * L := by
  intro P
  induction P with
  | nil => intro _; simp [len]
  | cons ch P ih =>
    intro h
    rw [len_cons, h ch (by simp), ih (fun c hc => h c (by simp [hc]))]
    simp; ring

/-- **A steering phase**: linear interpolation in `N` chunks, then a hold of `N_h` chunks. -/
theorem phase {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 < ρ) (hL : Even L) (hL25 : 25 ≤ L)
    {m : ℕ} (x0 : Fin m → Rec) (hm1 : 1 ≤ m) (hm : m ≤ w) (τA τB : Vec m) (N Nh : ℕ) (hN : 0 < N)
    (hspeed : 4 * ‖τB - τA‖ ≤ ρ * N) (E δ : ℝ) (hδ : m * L / 10 + ρ / 4 ≤ δ) (hE : E = δ ^ 2 / ρ + δ)
    (h0 : ‖expo x0 - τA‖ ≤ E)
    (hgapA : ∀ i j : Fin m, i < j → (L : ℝ) + 2 * E < τA j - τA i)
    (hgapB : ∀ i j : Fin m, i < j → (L : ℝ) + 2 * E < τB j - τB i)
    (hwinA : ∀ i, E ≤ τA i ∧ τA i ≤ (w ^ C : ℕ) - E) (hwinB : ∀ i, E ≤ τB i ∧ τB i ≤ (w ^ C : ℕ) - E)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : HistB x0 β) :
    ∃ P : List Chunk, P.length = N + Nh ∧ (∀ ch ∈ P, ch.1 = L ∧ ch.2.1 = ((L / 2 : ℕ) : ℤ)) ∧
      ‖expo (runList P x0) - τB‖ ≤ E ∧ HistB (runList P x0) (β / 2 ^ (N + Nh) + 2 * (3 / 2) ^ L) := by
  set τ := lpath τA τB N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hv : ∀ n, ‖τ (n + 1) - τ n‖ ≤ ρ / 4 := by
    intro n
    refine (lpath_step τA τB N n hN).trans ?_
    rw [div_le_iff₀ hN']; linarith
  have hsep : ∀ n (i j : Fin m), i ≠ j → (L : ℝ) + 2 * E < |τ n i - τ n j| := by
    intro n i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have := lpath_gap τA τB N n hN i j _ (hgapA i j h) (hgapB i j h)
      rw [abs_sub_comm]; exact this.trans_le (le_abs_self _)
    · have := lpath_gap τA τB N n hN j i _ (hgapA j i h) (hgapB j i h)
      exact this.trans_le (le_abs_self _)
  have hwin : ∀ n i, ((0 : ℤ) : ℝ) + E ≤ τ n i ∧ τ n i ≤ ((0 : ℤ) : ℝ) + (w ^ C : ℕ) - E := by
    intro n i
    have := lpath_win τA τB N n hN i E ((w ^ C : ℕ) - E) (hwinA i) (hwinB i)
    simpa using this
  obtain ⟨x, hx0, hstep, hb⟩ := track hS hρ hL x0 0 hm1 hm τ E δ hδ hE
    (by simpa [τ, lpath_zero] using h0) hv hsep hwin (N + Nh)
  have hB := histB_hold hL25 x (N + Nh) hstep (by rw [hx0]; exact hβ) hβ0
  obtain ⟨P, hl, hP, hrun⟩ := seq_to_program (L := L) (s := ((L / 2 : ℕ) : ℤ)) (N + Nh) x
    (fun n hn => by obtain ⟨r, _, h⟩ := hstep n hn; exact ⟨r, h⟩)
  rw [hx0] at hrun
  refine ⟨P, hl, hP, ?_, ?_⟩
  · rw [hrun]
    have := hb (N + Nh) le_rfl
    rwa [show τ (N + Nh) = τB from lpath_end τA τB N _ hN (by omega)] at this
  · rw [hrun]; exact hB

end Collatz.Adic
