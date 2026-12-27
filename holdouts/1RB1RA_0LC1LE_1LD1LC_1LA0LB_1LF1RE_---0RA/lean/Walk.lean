import Macro
import TM.ResidueWalk

/-!
# The walk, many rounds at once

`nxt` (Macro.lean) is a walk steered by remainders (`TM.ResidueWalk`): the middle block `a` is the number, divided by 2
and multiplied by 3, and the left block `p` is the counter, 2 up when `a` is odd and 1 down when `a` is even.  `far_steps`
turns a long evaluated run into a bound for the machine: the rounds made, the `C` rounds the counter is good for, and
the time of the next round, which is at least the square of the middle block, halved.
-/

namespace H9785

open TM

def W : ResidueWalk.Walk where
  q := 2
  p := 3
  A := fun r => if r = 0 then 2 else 4
  g := fun r c => if r = 0 then (match c with | 0 => none | c + 1 => some c) else some (c + 2)
  hq := by decide

theorem W_nxt (p a : Nat) : nxt (p, a) = (W.nxt a p).map fun x => (x.2, x.1) := by
  unfold nxt ResidueWalk.Walk.nxt
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h | h <;> cases p <;> simp [W, h]

theorem W_slow : ResidueWalk.Slow W := by
  intro r c hc
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  by_cases hr : r = 0
  · exact ⟨c, by simp [W, hr], by omega⟩
  · exact ⟨c + 3, by simp [W, hr], by omega⟩

theorem W_grow : ∀ r, r < W.q → W.p * r ≤ W.q * W.A r := by
  intro r hr
  change r < 2 at hr
  change 3 * r ≤ 2 * (if r = 0 then 2 else 4)
  split <;> omega

theorem orbit_go : ∀ (k i p a : Nat) {a' p' : Nat}, orbit i = some (p, a) →
    ResidueWalk.go W k a p = some (a', p') → orbit (i + k) = some (p', a')
  | 0, i, p, a, a', p', h, hg => by cases hg; exact h
  | k + 1, i, p, a, a', p', h, hg => by
    simp only [ResidueWalk.go] at hg
    split at hg
    · next a₁ p₁ h₁ =>
      rw [show i + (k + 1) = i + 1 + k by omega]
      refine orbit_go k (i + 1) p₁ a₁ ?_ hg
      simp only [orbit, h, Option.bind_some, W_nxt, h₁, Option.map_some]
    · cases hg

theorem orbit_before {n : Nat} : ∀ i, orbit (n + i) ≠ none → orbit n ≠ none := by
  intro i
  induction i with
  | zero => exact id
  | succ i ih => intro h; exact ih fun h' => h (by rw [← Nat.add_assoc]; simp only [orbit, h', Option.bind_none])

/-! ## Time -/

/-- `k` sweeps take at least `3 k^2` steps. -/
theorem sweeps_time (p : Nat) : ∀ k a b, ∃ t c, 3 * (k * k) + 2 * (k * b) ≤ t ∧
    steps t (Q p (a + 2 * k + 1) (b + 1)) = some c
  | 0, a, b => ⟨0, _, by omega, rfl⟩
  | k + 1, a, b => by
    obtain ⟨t, c, ht, h⟩ := sweeps_time p k a (b + 3)
    have h₁ : steps (2 * b + 13) (Q p (a + 2 * k + 3) (b + 1)) = some (Q p (a + 2 * k + 1) (b + 4)) := by
      have h := inner (a + 2 * k) b (rep p [true] blank)
      simp only [ones_cons] at h
      exact h
    refine ⟨2 * b + 13 + t, c, ?_, steps_seq trans h₁ h⟩
    have e₁ : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by grind
    have e₂ : (k + 1) * b = k * b + b := by grind
    have e₃ : k * (b + 3) = k * b + 3 * k := by grind
    omega

/-- A round that starts with a long middle block `a` takes at least `a^2 / 2` steps (all but its end). -/
theorem round_time (p : Nat) {a : Nat} (ha : 32 ≤ a) : ∃ t c, a * a ≤ 2 * t ∧ steps t (Q p a 2) = some c := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r ≤ 1 ∧ a = r + 2 * k + 1 := ⟨(a - 1) / 2, (a - 1) % 2, by omega, by omega⟩
  obtain ⟨t, c, ht, h⟩ := sweeps_time p k r 1
  refine ⟨t, c, ?_, h⟩
  have h₁ : (r + 2 * k + 1) * (r + 2 * k + 1) ≤ (2 * k + 2) * (2 * k + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : (2 * k + 2) * (2 * k + 2) = 4 * (k * k) + 8 * k + 4 := by grind
  have h₃ : 15 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
  omega

/-- **What a long run proves**: after `16 * 2^t` evaluated rounds with `p ≥ C` and `a ≥ 2^F`, the rounds up to
`16 * 2^t + 12 i` (for `12 i < C`) do not halt either, nor does the machine in its first `2^(2 (7 i + F) - 1)` steps. -/
theorem far_steps {t C F : Nat} (hF : 5 ≤ F) (h : ResidueWalk.far W t 7 2 C F = true) (i : Nat) (hi : 12 * i < C) :
    (∀ n, n ≤ 16 * 2 ^ t + 12 * i → orbit n ≠ none) ∧ ∃ c, steps (2 ^ (2 * (7 * i + F) - 1)) init = some c := by
  obtain ⟨a, p, _, hg, ha⟩ := ResidueWalk.far_sound W W_slow W_grow (a := 7) (b := 12) (by decide) h i hi
  have ho := orbit_go _ 0 2 7 rfl hg
  rw [Nat.zero_add] at ho
  constructor
  · intro n hn
    exact orbit_before (16 * 2 ^ t + 12 * i - n) (by rw [Nat.add_sub_cancel' hn, ho]; simp)
  · have h32 : 32 ≤ a := Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 5 ≤ 7 * i + F)) ha
    obtain ⟨_, T, _, hT⟩ := orbit_reached _ _ _ ho
    obtain ⟨u, c, hu, hc⟩ := round_time p h32
    have h₁ : 2 * 2 ^ (2 * (7 * i + F) - 1) ≤ 2 * u := by
      rw [← Nat.pow_succ', show (2 * (7 * i + F) - 1).succ = (7 * i + F) + (7 * i + F) by omega, Nat.pow_add]
      exact Nat.le_trans (Nat.mul_le_mul ha ha) hu
    have h₂ := steps_seq trans hT hc
    rw [show T + u = 2 ^ (2 * (7 * i + F) - 1) + (T + u - 2 ^ (2 * (7 * i + F) - 1)) by omega] at h₂
    exact TM.steps_le trans h₂

/-- The evaluated run, compiled here, so that a file that uses it does not interpret a copy of its own. -/
@[noinline] def run (t C F : Nat) : Bool := ResidueWalk.far W t 7 2 C F

/-- `far_steps` with plain numbers for the bounds. -/
theorem far_bound {t C F N X : Nat} (h : run t C F = true) (i : Nat)
    (hb : 5 ≤ F ∧ 12 * i < C ∧ N ≤ 16 * 2 ^ t + 12 * i ∧ X ≤ 2 * (7 * i + F) - 1) :
    (∀ n, n ≤ N → orbit n ≠ none) ∧ ∃ c, steps (2 ^ X) init = some c := by
  obtain ⟨h₁, c, h₂⟩ := far_steps hb.1 h i hb.2.1
  refine ⟨fun n hn => h₁ n (Nat.le_trans hn hb.2.2.1), ?_⟩
  have h₃ : 2 ^ X ≤ 2 ^ (2 * (7 * i + F) - 1) := Nat.pow_le_pow_right (by decide) hb.2.2.2
  rw [show 2 ^ (2 * (7 * i + F) - 1) = 2 ^ X + (2 ^ (2 * (7 * i + F) - 1) - 2 ^ X) by omega] at h₂
  exact TM.steps_le trans h₂

end H9785
