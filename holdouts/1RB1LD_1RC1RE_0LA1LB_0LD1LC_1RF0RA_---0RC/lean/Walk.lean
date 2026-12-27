import Round
import TM.ResidueWalk

/-!
# The walk, many rounds at once

`next` (Round.lean) is a walk steered by remainders (`TM.ResidueWalk`): `m` is the number, divided by 3 and multiplied
by 4, and `k` is the counter, 1 down when 3 divides `m` and 1 up otherwise.  `far_steps` turns a long evaluated run into
a bound for the machine: the rounds made, the `C` rounds the counter is good for, and the time of the next round, which
is at least `m^2`.
-/

namespace H91443

open TM

def Wk : ResidueWalk.Walk where
  q := 3
  p := 4
  A := fun r => if r = 2 then 5 else 4
  g := fun r c => if r = 0 then some (c - 1) else if r = 1 then some (c + 1) else
    (match c with | 0 => none | c + 1 => some (c + 2))
  hq := by decide

theorem W_nxt (m k : Nat) : next m k = Wk.nxt m k := by
  unfold next ResidueWalk.Walk.nxt
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;> cases k <;> simp [Wk, h]

theorem W_slow : ResidueWalk.Slow Wk := by
  intro r c hc
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  by_cases h0 : r = 0
  · exact ⟨c, by simp [Wk, h0], by omega⟩
  · by_cases h1 : r = 1
    · exact ⟨c + 2, by simp [Wk, h1], by omega⟩
    · exact ⟨c + 2, by simp [Wk, h0, h1], by omega⟩

theorem W_grow : ∀ r, r < Wk.q → Wk.p * r ≤ Wk.q * Wk.A r := by
  intro r hr
  change r < 3 at hr
  change 4 * r ≤ 3 * (if r = 2 then 5 else 4)
  split <;> omega

theorem orbit_go : ∀ (j i m k : Nat) {m' k' : Nat}, orbit i = some (m, k) →
    ResidueWalk.go Wk j m k = some (m', k') → orbit (i + j) = some (m', k')
  | 0, i, m, k, m', k', h, hg => by cases hg; exact h
  | j + 1, i, m, k, m', k', h, hg => by
    simp only [ResidueWalk.go] at hg
    split at hg
    · next m₁ k₁ h₁ =>
      rw [show i + (j + 1) = i + 1 + j by omega]
      refine orbit_go j (i + 1) m₁ k₁ ?_ hg
      simp only [orbit, h, W_nxt, h₁]
    · cases hg

theorem orbit_before {n : Nat} : ∀ i, orbit (n + i) ≠ none → orbit n ≠ none := by
  intro i
  induction i with
  | zero => exact id
  | succ i ih => intro h; exact ih fun h' => h (by rw [← Nat.add_assoc]; simp only [orbit, h'])

/-! ## Time -/

/-- The sweeps of a round take at least `15 u^2` steps. -/
theorem sweeps_time : ∀ u y k, ∃ t c, 15 * (u * u) ≤ t ∧ steps t (S u y k) = some c
  | 0, y, k => ⟨0, _, by omega, rfl⟩
  | u + 1, y, k => by
    obtain ⟨t, c, ht, h⟩ := sweeps_time u (y + 4) k
    refine ⟨30 * u + 64 + t, c, ?_, steps_seq trans (sweep' u y k) h⟩
    have : (u + 1) * (u + 1) = u * u + 2 * u + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    omega

/-- A round that starts with a long row `m` takes at least `m^2` steps, or halts first in a halting round. -/
theorem round_time {m k : Nat} (hm : 32 ≤ m) (hk : 1 ≤ k) : ∃ t c, m * m ≤ t ∧ steps t (E m k) = some c := by
  have key : ∃ n u y j, m ≤ 3 * u + 5 ∧ steps n (E m k) = some (S u y j) := by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 3 := ⟨m / 3 - 1, by omega⟩
      exact ⟨_, _, _, _, by omega, start0' t k⟩
    · obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 1 := ⟨m / 3, by omega⟩
      exact ⟨_, _, _, _, by omega, start1' t (k + 1)⟩
    · obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 5 := ⟨m / 3 - 1, by omega⟩
      exact ⟨_, _, _, _, by omega, start2' t k⟩
  obtain ⟨n, u, y, j, hu, h⟩ := key
  obtain ⟨t, c, ht, h'⟩ := sweeps_time u y j
  refine ⟨n + t, c, ?_, steps_seq trans h h'⟩
  have h₁ : m * m ≤ (3 * u + 5) * (3 * u + 5) := Nat.mul_le_mul hu hu
  have h₂ : 9 * u ≤ u * u := Nat.mul_le_mul_right u (by omega)
  have h₃ : (3 * u + 5) * (3 * u + 5) = 9 * (u * u) + 30 * u + 25 := by grind
  omega

/-- **What a long run proves**: after `16 * 2^t` evaluated rounds with `k ≥ C` and `m ≥ 2^E`, the rounds up to
`16 * 2^t + 29 i` (for `29 i < C`) do not halt either, nor does the machine in its first `2^(2 (12 i + E))` steps. -/
theorem far_steps {t C F : Nat} (hE : 5 ≤ F) (h : ResidueWalk.far Wk t 8 1 C F = true) (i : Nat) (hi : 29 * i < C) :
    (∀ n, n ≤ 16 * 2 ^ t + 29 * i → orbit n ≠ none) ∧ ∃ c, steps (2 ^ (2 * (12 * i + F))) init = some c := by
  obtain ⟨m, k, hk, hg, hm⟩ := ResidueWalk.far_sound Wk W_slow W_grow (a := 12) (b := 29) (by decide) h i hi
  have ho := orbit_go _ 0 8 1 rfl hg
  rw [Nat.zero_add] at ho
  constructor
  · intro n hn
    exact orbit_before (16 * 2 ^ t + 29 * i - n) (by rw [Nat.add_sub_cancel' hn, ho]; simp)
  · have h32 : 32 ≤ m := Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 5 ≤ 12 * i + F)) hm
    obtain ⟨T, _, hT⟩ := reach _ _ _ ho
    obtain ⟨u, c, hu, hc⟩ := round_time (k := k) h32 hk
    have h₁ : 2 ^ (2 * (12 * i + F)) ≤ u := by
      rw [Nat.two_mul, Nat.pow_add]
      exact Nat.le_trans (Nat.mul_le_mul hm hm) hu
    have h₂ := steps_seq trans hT hc
    rw [show T + u = 2 ^ (2 * (12 * i + F)) + (T + u - 2 ^ (2 * (12 * i + F))) by omega] at h₂
    exact TM.steps_le trans h₂

/-- The evaluated run, compiled here, so that a file that uses it does not interpret a copy of its own. -/
@[noinline] def run (t C F : Nat) : Bool := ResidueWalk.far Wk t 8 1 C F

/-- `far_steps` with plain numbers for the bounds. -/
theorem far_bound {t C F N X : Nat} (h : run t C F = true) (i : Nat)
    (hb : 5 ≤ F ∧ 29 * i < C ∧ N ≤ 16 * 2 ^ t + 29 * i ∧ X ≤ 2 * (12 * i + F)) :
    (∀ n, n ≤ N → orbit n ≠ none) ∧ ∃ c, steps (2 ^ X) init = some c := by
  obtain ⟨h₁, c, h₂⟩ := far_steps hb.1 h i hb.2.1
  refine ⟨fun n hn => h₁ n (Nat.le_trans hn hb.2.2.1), ?_⟩
  have h₃ : 2 ^ X ≤ 2 ^ (2 * (12 * i + F)) := Nat.pow_le_pow_right (by decide) hb.2.2.2
  rw [show 2 ^ (2 * (12 * i + F)) = 2 ^ X + (2 ^ (2 * (12 * i + F)) - 2 ^ X) by omega] at h₂
  exact TM.steps_le trans h₂

end H91443
