import CollatzLHard.Probability

/-!
# Lemma 1, "Reaching good differences": the occupation bound

An abstract chain driven by fair bits: states `σ`, a successor `step σ β` for each bit `β ∈ {0, 1}`, an integer
statistic `D σ`, and a predictable event `dis σ` ("the parities disagree at the next step").  When `dis σ` holds
the two successors move `D` by `+1` and `−1`; otherwise both keep `D`.  Probabilities over the bits are written as
recursions (`pr`): `pr Q (n+1) σ` is the average over the first bit of `pr Q n` at the successor.

* `occ Q n σ = Σ_{s<n} Pr(Q at time s)`, the expected occupation time of `Q` over `n` steps;
* `wait n σ`, the expected number of steps up to and including the first disagreement, capped at `n`;
* `srw S n d`, the expected occupation time of `S` by `n` steps of the simple random walk from `d`.

`occ_le_srw`: if the expected waiting time is at most `K` throughout (on an invariant family of state sets), then
the occupation time of `{σ : D σ ∈ S}` is at most `K` times that of the simple walk.  This is the draft's "counting
the entire waiting interval at each such value, using the conditional mean bound".
-/

namespace Collatz

open Finset

section Abstract

variable {St : Type*} (step : St → ℤ → St)

/-- Probability of `Q` at time `n`, by recursion over the bits. -/
noncomputable def pr (Q : St → Prop) [DecidablePred Q] : ℕ → St → ℝ
  | 0, σ => if Q σ then 1 else 0
  | n + 1, σ => (pr Q n (step σ 0) + pr Q n (step σ 1)) / 2

/-- Expected occupation time of `Q` during the first `n` steps. -/
noncomputable def occ (Q : St → Prop) [DecidablePred Q] (n : ℕ) (σ : St) : ℝ :=
  ∑ s ∈ range n, pr step Q s σ

theorem pr_nonneg (Q : St → Prop) [DecidablePred Q] : ∀ n σ, 0 ≤ pr step Q n σ
  | 0, σ => by simp only [pr]; split_ifs <;> norm_num
  | n + 1, σ => by
    simp only [pr]; have := pr_nonneg Q n (step σ 0); have := pr_nonneg Q n (step σ 1); positivity

theorem pr_le_one (Q : St → Prop) [DecidablePred Q] : ∀ n σ, pr step Q n σ ≤ 1
  | 0, σ => by simp only [pr]; split_ifs <;> norm_num
  | n + 1, σ => by
    simp only [pr]; have := pr_le_one Q n (step σ 0); have := pr_le_one Q n (step σ 1); linarith

theorem occ_succ (Q : St → Prop) [DecidablePred Q] (n : ℕ) (σ : St) :
    occ step Q (n + 1) σ = (if Q σ then 1 else 0) + (occ step Q n (step σ 0) + occ step Q n (step σ 1)) / 2 := by
  simp only [occ]
  rw [sum_range_succ', add_comm]
  simp only [pr, ← sum_div, sum_add_distrib]

variable (dis : St → Prop) [DecidablePred dis]

/-- Expected number of steps up to and including the first disagreement, capped at `n`. -/
noncomputable def wait : ℕ → St → ℝ
  | 0, _ => 0
  | n + 1, σ => 1 + if dis σ then 0 else (wait n (step σ 0) + wait n (step σ 1)) / 2

theorem wait_nonneg : ∀ n σ, 0 ≤ wait step dis n σ
  | 0, σ => le_refl _
  | n + 1, σ => by
    simp only [wait]; have := wait_nonneg n (step σ 0); have := wait_nonneg n (step σ 1)
    split_ifs <;> positivity

end Abstract

/-- Occupation time of `S` by `n` steps of the simple random walk started at `d`. -/
noncomputable def srw (S : ℤ → Prop) [DecidablePred S] : ℕ → ℤ → ℝ
  | 0, _ => 0
  | n + 1, d => (if S d then 1 else 0) + (srw S n (d + 1) + srw S n (d - 1)) / 2

/-- The same, without the starting time. -/
noncomputable def rw' (S : ℤ → Prop) [DecidablePred S] : ℕ → ℤ → ℝ
  | 0, _ => 0
  | n + 1, d => (srw S n (d + 1) + srw S n (d - 1)) / 2

theorem srw_nonneg (S : ℤ → Prop) [DecidablePred S] : ∀ n d, 0 ≤ srw S n d
  | 0, d => le_refl _
  | n + 1, d => by
    simp only [srw]; have := srw_nonneg S n (d + 1); have := srw_nonneg S n (d - 1)
    split_ifs <;> positivity

theorem srw_mono (S : ℤ → Prop) [DecidablePred S] : ∀ n d, srw S n d ≤ srw S (n + 1) d
  | 0, d => by simp only [srw]; have := srw_nonneg S 0 (d + 1); have := srw_nonneg S 0 (d - 1); split_ifs <;>
      simp
  | n + 1, d => by
    have h1 := srw_mono S n (d + 1); have h2 := srw_mono S n (d - 1)
    simp only [srw] at h1 h2 ⊢; linarith

theorem rw'_mono (S : ℤ → Prop) [DecidablePred S] : ∀ n d, rw' S n d ≤ rw' S (n + 1) d
  | 0, d => by simp only [rw']; have := srw_nonneg S 0 (d + 1); have := srw_nonneg S 0 (d - 1); linarith
  | n + 1, d => by
    have h1 := srw_mono S n (d + 1); have h2 := srw_mono S n (d - 1)
    simp only [rw']; linarith

theorem rw'_nonneg (S : ℤ → Prop) [DecidablePred S] (n : ℕ) (d : ℤ) : 0 ≤ rw' S n d := by
  cases n with
  | zero => exact le_refl _
  | succ n => simp only [rw']; have := srw_nonneg S n (d + 1); have := srw_nonneg S n (d - 1); positivity

section Abstract

variable {St : Type*} (step : St → ℤ → St) (dis : St → Prop) [DecidablePred dis] (D : St → ℤ)
  (S : ℤ → Prop) [DecidablePred S]

/-- The potential bound behind the occupation bound. -/
theorem occ_le_potential
    (hdis : ∀ σ, dis σ → (D (step σ 0) = D σ + 1 ∧ D (step σ 1) = D σ - 1) ∨
      (D (step σ 0) = D σ - 1 ∧ D (step σ 1) = D σ + 1))
    (hagree : ∀ σ, ¬ dis σ → ∀ β, D (step σ β) = D σ)
    (K : ℝ) (hK : 0 ≤ K) (I : ℕ → Set St) (hI : ∀ n σ β, σ ∈ I (n + 1) → step σ β ∈ I n)
    (hw : ∀ n σ, σ ∈ I n → wait step dis n σ ≤ K) :
    ∀ n σ, σ ∈ I n → occ step (fun σ => S (D σ)) n σ ≤
      (if S (D σ) then wait step dis n σ else 0) + K * rw' S n (D σ) := by
  -- the potential at a successor is at most `K` times the walk's occupation time
  have aux : ∀ n σ', σ' ∈ I n → (if S (D σ') then wait step dis n σ' else 0) + K * rw' S n (D σ') ≤
      K * srw S n (D σ') := by
    intro n σ' hσ'
    cases n with
    | zero => simp [wait, rw', srw]
    | succ n =>
      have := hw (n + 1) σ' hσ'
      simp only [srw, rw'] at *
      split_ifs <;> nlinarith [rw'_nonneg S (n + 1) (D σ')]
  intro n
  induction n with
  | zero => intro σ _; simp [occ, wait, rw']
  | succ n ih =>
    intro σ hσ
    have h0 := ih (step σ 0) (hI n σ 0 hσ)
    have h1 := ih (step σ 1) (hI n σ 1 hσ)
    rw [occ_succ]
    by_cases hd : dis σ
    · have a0 := aux n (step σ 0) (hI n σ 0 hσ)
      have a1 := aux n (step σ 1) (hI n σ 1 hσ)
      have hwait : wait step dis (n + 1) σ = 1 := by simp [wait, hd]
      rw [hwait]
      rcases hdis σ hd with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · rw [e0] at a0 h0; rw [e1] at a1 h1
        simp only [rw']
        split_ifs <;> nlinarith
      · rw [e0] at a0 h0; rw [e1] at a1 h1
        simp only [rw']
        split_ifs <;> nlinarith
    · have e0 := hagree σ hd 0
      have e1 := hagree σ hd 1
      rw [e0] at h0; rw [e1] at h1
      have hm := rw'_mono S n (D σ)
      have hwait : wait step dis (n + 1) σ = 1 + (wait step dis n (step σ 0) + wait step dis n (step σ 1)) / 2 := by
        simp [wait, hd]
      rw [hwait]
      split_ifs at h0 h1 ⊢ <;> nlinarith

/-- **The occupation bound.** -/
theorem occ_le_srw
    (hdis : ∀ σ, dis σ → (D (step σ 0) = D σ + 1 ∧ D (step σ 1) = D σ - 1) ∨
      (D (step σ 0) = D σ - 1 ∧ D (step σ 1) = D σ + 1))
    (hagree : ∀ σ, ¬ dis σ → ∀ β, D (step σ β) = D σ)
    (K : ℝ) (hK : 0 ≤ K) (I : ℕ → Set St) (hI : ∀ n σ β, σ ∈ I (n + 1) → step σ β ∈ I n)
    (hw : ∀ n σ, σ ∈ I n → wait step dis n σ ≤ K) (n : ℕ) (σ : St) (hσ : σ ∈ I n) :
    occ step (fun σ => S (D σ)) n σ ≤ K * srw S n (D σ) := by
  have h := occ_le_potential step dis D S hdis hagree K hK I hI hw n σ hσ
  cases n with
  | zero => simp [occ, srw]
  | succ n =>
    have := hw (n + 1) σ hσ
    simp only [srw, rw'] at h ⊢
    split_ifs at h ⊢ <;> nlinarith

end Abstract

end Collatz
