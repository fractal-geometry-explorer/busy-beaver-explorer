import BlankRun

/-!
# 1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA: a proved run through level 2

`BlankRun.lean` ends at the first record of level 2, `cfg 17 0 (tl (N + 20) s2)` with 10^771 ≤ N.  A phase reads at most
four words of the tail and never stops while four are left (`phase_some`), so level 2 is long whatever its digits are.
`triple`: within two phases, at most eight words, n at least triples, and the steps are at least the new n.  Iterated
(`triples`), n is at least 72 · 3^K after K rounds of this, for every K with 8 K ≤ N + 16.

`long_run`: from blank tape the machine makes at least 10^(5 · 10^769) steps.  Nothing is computed here but the first
level; the numbers of level 2 are only bounded.
-/

set_option exponentiation.threshold 2000

namespace H66813

open TM

/-- A phase from a row that ends a level's reset with long periods (r = 0, 3, 4) triples n, once n ≥ 60. -/
theorem triple_one {n r t : Nat} (hr : r = 0 ∨ r = 3 ∨ r = 4) (hn : 60 ≤ n) (ht : 4 ≤ t) :
    ∃ n' r' t', phase (n, r, t) = some (n', r', t') ∧ r' < 5 ∧ 3 * n ≤ n' ∧ n' ≤ phaseSteps (n, r, t) ∧ t - 4 ≤ t' := by
  rcases hr with rfl | rfl | rfl
  · refine ⟨10 + 31 * ((n + 5) / 2 / 5), (n + 5) / 2 % 5, t - 4, by simp [phase, reset, ht], by omega, by omega, ?_, by omega⟩
    simp only [phaseSteps, reset, ht, ite_true, resetSteps]
    split <;> omega
  · have h3 : 3 ≤ t := by omega
    refine ⟨10 + 31 * ((n + 25) / 2 / 5), (n + 25) / 2 % 5, t - 3, by simp [phase, reset, h3], by omega, by omega, ?_, by omega⟩
    simp only [phaseSteps, reset, h3, ite_true, resetSteps]
    split <;> omega
  · have h2 : 2 ≤ t := by omega
    refine ⟨10 + 31 * ((n + 26) / 2 / 5), (n + 26) / 2 % 5, t - 2, by simp [phase, reset, h2], by omega, by omega, ?_, by omega⟩
    simp only [phaseSteps, reset, h2, ite_true, resetSteps]
    split <;> omega

/-- The other two rows (r = 1, 2) go to r = 0 with n not smaller. -/
theorem to_zero {n r t : Nat} (hr : r = 1 ∨ r = 2) (hn : 1 ≤ n) (ht : 4 ≤ t) :
    ∃ n' t', phase (n, r, t) = some (n', 0, t') ∧ n ≤ n' ∧ t - 4 ≤ t' := by
  rcases hr with rfl | rfl
  · exact ⟨n + 12, t - 1, by simp [phase, reset, show 1 ≤ t by omega], by omega, by omega⟩
  · exact ⟨n + 32, t - 4, by simp [phase, reset, hn, ht], by omega, by omega⟩

/-- With eight words left the machine reaches a phase end with n at least three times as large, in at least that many
steps, and has used at most eight words. -/
theorem triple {n r t : Nat} (hr : r < 5) (hn : 60 ≤ n) (ht : 8 ≤ t) (R : Tape) :
    ∃ n' r' t' s, steps s (cfg n r (tl t R)) = some (cfg n' r' (tl t' R)) ∧ r' < 5 ∧ 3 * n ≤ n' ∧ n' ≤ s ∧ t ≤ t' + 8 := by
  by_cases h : r = 1 ∨ r = 2
  · obtain ⟨n1, t1, h1, hn1, ht1⟩ := to_zero (n := n) (t := t) h (by omega) (by omega)
    obtain ⟨n2, r2, t2, h2, hr2, hn2, hs, ht2⟩ := triple_one (n := n1) (r := 0) (t := t1) (Or.inl rfl) (by omega) (by omega)
    exact ⟨n2, r2, t2, _, steps_seq trans (phase_spec h1 R) (phase_spec h2 R), hr2, by omega, by omega, by omega⟩
  · obtain ⟨n2, r2, t2, h2, hr2, hn2, hs, ht2⟩ := triple_one (n := n) (r := r) (t := t) (by omega) hn (by omega)
    exact ⟨n2, r2, t2, _, phase_spec h2 R, hr2, hn2, hs, by omega⟩

theorem triples (R : Tape) : ∀ K {n r t : Nat}, r < 5 → 60 ≤ n → 8 * K ≤ t →
    ∃ n' r' t' s, steps s (cfg n r (tl t R)) = some (cfg n' r' (tl t' R)) ∧ r' < 5 ∧ 3 ^ K * n ≤ n' ∧ n' ≤ s + n ∧
      t ≤ t' + 8 * K := by
  intro K
  induction K with
  | zero => intro n r t hr _ _; exact ⟨n, r, t, 0, rfl, hr, by omega, by omega, by omega⟩
  | succ K ih =>
    intro n r t hr hn ht
    obtain ⟨n1, r1, t1, s1, h1, hr1, hn1, _, ht1⟩ := triple (t := t) hr hn (by omega) R
    obtain ⟨n2, r2, t2, s2, h2, hr2, hn2, hs2, ht2⟩ := ih (n := n1) (r := r1) (t := t1) hr1 (by omega) (by omega)
    refine ⟨n2, r2, t2, s1 + s2, steps_seq trans h1 h2, hr2, ?_, by omega, by omega⟩
    calc 3 ^ (K + 1) * n = 3 ^ K * (3 * n) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 3 ^ K * n1 := Nat.mul_le_mul_left _ hn1
      _ ≤ n2 := hn2

/-- From the start of a level with T words, for every suffix: 3^K steps and more, for every K with 8 K + 4 ≤ T. -/
theorem level_long (R : Tape) (K T : Nat) (h : 8 * K + 4 ≤ T) :
    ∃ s c, 3 ^ K ≤ s ∧ steps s (cfg 17 0 (tl T R)) = some c := by
  have hp : phase (17, 0, T) = some (72, 1, T - 4) := by simp [phase, reset, show 4 ≤ T by omega]
  obtain ⟨n, r, t, s, hs, _, hn, hle, _⟩ := triples R K (n := 72) (r := 1) (t := T - 4) (by omega) (by omega) (by omega)
  refine ⟨_, _, ?_, steps_seq trans (phase_spec hp R) hs⟩
  have : 1 ≤ 3 ^ K := Nat.pow_pos (by omega)
  have : 1 ≤ phaseSteps (17, 0, T) := by simp [phaseSteps, reset, show 4 ≤ T by omega, resetSteps]; omega
  omega

theorem ten_le_three (j : Nat) : 10 ^ (10 * j) ≤ 3 ^ (21 * j) := by
  rw [Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) j

/-- **From blank tape the machine makes at least 10^(5 · 10^769) steps.** -/
theorem long_run : ∃ s c, 10 ^ (5 * 10 ^ 769) ≤ s ∧ steps s init = some c := by
  obtain ⟨N, s0, _, hN, _, _, h0⟩ := blank_to_level2
  have key : ∀ j m : Nat, m = 10 * j → 8 * (21 * j) + 4 ≤ N + 20 → ∃ s c, 10 ^ m ≤ s ∧ steps s init = some c := by
    rintro j m rfl hj
    obtain ⟨s, c, hs, hc⟩ := level_long s2 (21 * j) (N + 20) hj
    exact ⟨_, c, Nat.le_trans (ten_le_three j) (Nat.le_trans hs (Nat.le_add_left s s0)), steps_seq trans h0 hc⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 5 * 10 ^ 769 := ⟨_, rfl⟩
  have e : m = 10 * (5 * 10 ^ 768) := hm.trans (by decide)
  rw [← hm]
  refine key (5 * 10 ^ 768) _ e (Nat.le_trans ?_ (Nat.le_trans hN (Nat.le_add_right N 20)))
  decide

end H66813
