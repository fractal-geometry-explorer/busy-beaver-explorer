import BB6.CleanTree

/-!
# How many steps a run takes from clean tape to clean tape

The theorems on clean tapes say that the machine gets from one to the next in *some* number of steps.  Here the number
is bounded from below.  From the clean tape of width W the gap first bounces all the way to the end marker, which takes
at least 6·((W − 6)/4)² steps (`clean_first_round`).  A `Hop J W` is a run of the mark model from the clean tape of width W
to a wider one of width at most W + J, so width is only gained slowly, J cells per 3/8·W² steps: if every clean tape
of width in [Γ, H) has such a hop, the run from any of them reaches one of width at least H, and only after more
than about H³ / (8 J) steps (`hop_chain`).
-/

namespace BB6

/-- The mark model runs from the clean tape of width `W` to a wider one, at most `J` cells wider. -/
def Hop (J W : Nat) : Prop :=
  ∃ n W', 0 < n ∧ roundsZ 1000 n [⟨.M, W - 2⟩] W = .newRound [⟨.M, W' - 2⟩] W' ∧ W < W' ∧ W' ≤ W + J

/-- One round of the model from a clean tape of width `W ≥ 10` stands for at least 6·((W − 6)/4)² machine steps. -/
theorem clean_first_round (fuel W : Nat) (h10 : 10 ≤ W) (hW : W % 2 = 0)
    (hnu : roundZ (fuel + 1) [] 1 [⟨.M, W - 2⟩] W ≠ .uncovered) :
    ∃ n, 6 * ((W - 6) / 4) * ((W - 6) / 4) ≤ n ∧
      steps n (roundStart [⟨.M, W - 2⟩] W) = (roundZ (fuel + 1) [] 1 [⟨.M, W - 2⟩] W).cfg ∧
      (roundZ (fuel + 1) [] 1 [⟨.M, W - 2⟩] W).wf := by
  have hL0 : leftOK 1 false [] := ⟨fun _ => rfl, fun _ => rfl⟩
  have hok := gapEvent_ok [] 1 [⟨.M, W - 2⟩] W ⟨hL0, Or.inl (roundWF_one.mpr ⟨by omega, hW⟩)⟩
  have hL := leftOK_oneBefore hL0
  by_cases h4 : (W - 6) % 4 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, W = 6 + 4 * k := ⟨(W - 6) / 4, by omega⟩
    have hev : gapEvent [] 1 [⟨.M, 6 + 4 * k - 2⟩] (6 + 4 * k) = .gap [⟨.M, 1 + 2 * k - 1⟩] (1 + 2 * k + 1) [] (6 + 4 * k) := by
      have a1 : ¬ (6 + 4 * k - 2 < 1 + 3) := by omega
      have a2 : ¬ ((6 + 4 * k - 2 - (1 + 3)) % 2 = 1) := by omega
      have a3 : (6 + 4 * k - 2 - (1 + 3)) % 4 = 0 := by omega
      have a4 : ¬ (6 + 4 * k - 2 - (1 + 3) = 0 ∧ wallFreeB 1 [] = false) := by omega
      have a5 : (6 + 4 * k - 2 - (1 + 3)) / 2 = 2 * k := by omega
      simp only [gapEvent, a1, a2, a3, a4, a5, ite_false, ite_true]
    have h₁ := ev_swap' [] [] 1 k (6 + 4 * k) hL (Or.inl (by omega)) (by simp only [zeroAfter]; omega)
    rw [show 1 + 3 + 4 * k = 6 + 4 * k - 2 by omega] at h₁
    rw [hev] at hok
    simp only [roundZ, hev] at hnu ⊢
    obtain ⟨n₂, h₂, hw⟩ := roundZ_run fuel _ _ _ _ hok.2 hnu
    refine ⟨_, ?_, steps_seq_any h₁ h₂, hw⟩
    rw [bounceSteps_eq, show (6 + 4 * k - 6) / 4 = k by omega]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, W = 8 + 4 * k := ⟨(W - 8) / 4, by omega⟩
    have hev : gapEvent [] 1 [⟨.M, 8 + 4 * k - 2⟩] (8 + 4 * k) = .pkt [] (1 + 2 * k - 1) [⟨.W, 1 + 2 * k + 4⟩] (8 + 4 * k) := by
      have a1 : ¬ (8 + 4 * k - 2 < 1 + 3) := by omega
      have a2 : ¬ ((8 + 4 * k - 2 - (1 + 3)) % 2 = 1) := by omega
      have a3 : ¬ ((8 + 4 * k - 2 - (1 + 3)) % 4 = 0) := by omega
      have a4 : ¬ (8 + 4 * k - 2 - (1 + 3) = 2) := by omega
      have a5 : 1 + (8 + 4 * k - 2 - (1 + 3)) / 2 - 2 = 1 + 2 * k - 1 := by omega
      have a6 : 1 + (8 + 4 * k - 2 - (1 + 3)) / 2 + 3 = 1 + 2 * k + 4 := by omega
      simp only [gapEvent, a1, a2, a3, a4, a5, a6, ite_false]
    have h₁ := ev_merge' [] [] 1 k (8 + 4 * k) hL (Or.inl (by omega)) (by simp only [zeroAfter]; omega)
    rw [show 1 + 3 + 4 * k + 2 = 8 + 4 * k - 2 by omega] at h₁
    rw [hev] at hok
    simp only [roundZ, hev] at hnu ⊢
    obtain ⟨-, hL', hR'⟩ := hok
    have hnu' := cont_ne_uncovered hnu
    obtain ⟨n₂, h₂⟩ := pktBack_run _ _ _ _ hL' hR' hnu'
    have hw := pktBack_wf _ _ _ _ hL' hR'
    have hc : 6 * ((8 + 4 * k - 6) / 4) * ((8 + 4 * k - 6) / 4) ≤ bounceSteps k 1 + 31 := by
      rw [bounceSteps_eq, show (8 + 4 * k - 6) / 4 = k by omega]
      omega
    generalize pktBack [] (1 + 2 * k - 1) [⟨.W, 1 + 2 * k + 4⟩] (8 + 4 * k) = r at h₂ hw hnu hnu' ⊢
    cases r with
    | gap msL'' g'' msR'' W'' =>
      simp only [PR'.cont] at hnu ⊢
      simp only [PR'.cfg] at h₂
      obtain ⟨n₃, h₃, hw₃⟩ := roundZ_run fuel msL'' g'' msR'' W'' ⟨hw.1, Or.inl hw.2⟩ hnu
      exact ⟨_, Nat.le_trans hc (Nat.le_add_right _ _), steps_seq_any h₁ (steps_seq_any h₂ h₃), hw₃⟩
    | newRound ms W'' => exact ⟨_, Nat.le_trans hc (Nat.le_add_right _ _), steps_seq_any h₁ h₂, hw⟩
    | halt => exact ⟨_, Nat.le_trans hc (Nat.le_add_right _ _), steps_seq_any h₁ h₂, hw⟩
    | uncovered => exact absurd rfl hnu'

/-- A hop from the clean tape of width `W`, as a run of the machine, with its cost. -/
theorem Hop.run {J W : Nat} (h : Hop J W) (h10 : 10 ≤ W) (hW : W % 2 = 0) :
    ∃ k W', 6 * ((W - 6) / 4) * ((W - 6) / 4) ≤ k ∧
      steps k (roundStart [⟨.M, W - 2⟩] W) = some (roundStart [⟨.M, W' - 2⟩] W') ∧ W < W' ∧ W' ≤ W + J ∧ W' % 2 = 0 := by
  obtain ⟨n, W', hn, hr, h1, h2⟩ := h
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [roundsZ] at hr
  have hnu : roundZ (999 + 1) [] 1 [⟨.M, W - 2⟩] W ≠ .uncovered := by
    intro h'; rw [show (1000 : Nat) = 999 + 1 from rfl, h'] at hr; cases hr
  obtain ⟨a, ha, hsa, hwf⟩ := clean_first_round 999 W h10 hW hnu
  rw [show (1000 : Nat) = 999 + 1 from rfl] at hr
  generalize roundZ (999 + 1) [] 1 [⟨.M, W - 2⟩] W = r at hr hsa hwf
  cases r with
  | newRound ms V =>
    simp only at hr
    obtain ⟨b, hsb, hwb⟩ := rounds_run (999 + 1) n ms V hwf (by rw [hr]; intro h; cases h)
    rw [hr] at hsb hwb
    exact ⟨a + b, W', by omega, steps_seq_any hsa hsb, h1, h2, (roundWF_one.mp hwb).2⟩
  | _ => cases hr

/-- The cube bound for one hop: with c = W − 9 − J and δ ≤ J cells gained, (c + δ)³ − c³ ≤ 8 J · 6((W − 6)/4)². -/
theorem cube_step {J c d k : Nat} (hd : d ≤ J) (hk : 6 * ((c + J + 3) / 4) * ((c + J + 3) / 4) ≤ k) :
    (c + d) ^ 3 ≤ c ^ 3 + 8 * J * k := by
  have hq : c + J ≤ 4 * ((c + J + 3) / 4) := by omega
  generalize (c + J + 3) / 4 = q at hk hq
  -- (c + d)³ − c³ = d (3c² + 3cd + d²) ≤ 3 J (c + J)² ≤ 48 J q²
  have e : (c + d) ^ 3 = c ^ 3 + d * ((c * c + c * c + c * c) + (c * d + c * d + c * d) + d * d) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
    omega
  have h1 : (c * c + c * c + c * c) + (c * d + c * d + c * d) + d * d ≤ 3 * ((c + d) * (c + d)) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d c]; omega
  have h2 : (c + d) * (c + d) ≤ (4 * q) * (4 * q) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : 3 * ((4 * q) * (4 * q)) = 8 * (6 * q * q) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm q]; omega
  have h4 : (c * c + c * c + c * c) + (c * d + c * d + c * d) + d * d ≤ 8 * k := by omega
  rw [e, Nat.mul_comm 8 J, Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul hd h4) _

/-- **A chain of hops.**  If every clean tape of even width in [Γ, H) has a hop of at most J cells, then the run from the clean
tape of width W₀ ≥ Γ reaches a clean tape of even width at least H, with 8·J times the steps at least (H − 9 − J)³ − (W₀ − 9 − J)³. -/
theorem hop_chain {J Γ H : Nat} (hΓ : 10 + J ≤ Γ) (hop : ∀ W, W % 2 = 0 → Γ ≤ W → W < H → Hop J W) :
    ∀ (m W : Nat), H - W ≤ m → W % 2 = 0 → Γ ≤ W → ∃ k W', H ≤ W' ∧ W' % 2 = 0 ∧ W ≤ W' ∧
      steps k (roundStart [⟨.M, W - 2⟩] W) = some (roundStart [⟨.M, W' - 2⟩] W') ∧
      (W' - 9 - J) ^ 3 ≤ (W - 9 - J) ^ 3 + 8 * J * k := by
  intro m
  induction m with
  | zero => intro W hm hW hG; exact ⟨0, W, by omega, hW, Nat.le_refl _, rfl, by omega⟩
  | succ m ih =>
    intro W hm hW hG
    by_cases hH : H ≤ W
    · exact ⟨0, W, hH, hW, Nat.le_refl _, rfl, by omega⟩
    obtain ⟨a, V, hc, hs, h1, h2, h3⟩ := (hop W hW hG (by omega)).run (by omega) hW
    obtain ⟨b, W', h4, h5, h6, h7, h8⟩ := ih V (by omega) h3 (by omega)
    refine ⟨a + b, W', h4, h5, by omega, steps_seq hs h7, ?_⟩
    have hcube := cube_step (J := J) (c := W - 9 - J) (d := V - W) (k := a) (by omega)
      (by rw [show W - 9 - J + J + 3 = W - 6 by omega]; exact hc)
    rw [show W - 9 - J + (V - W) = V - 9 - J by omega] at hcube
    rw [Nat.mul_add]
    omega

end BB6
