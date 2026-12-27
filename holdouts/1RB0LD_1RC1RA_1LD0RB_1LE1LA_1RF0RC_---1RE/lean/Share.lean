import Macro
import TM.FairShare

/-!
# How an epoch ends: a halt for exactly half of all starts

A phase start `(a, K, j)` with `a` cells of wall left uses up one cell per phase; with none left the machine halts if `K`
is even and builds a new wall if `K` is odd (`mstep`, Macro.lean).  `j` is the parity of the last `K`.  The parities
are exact coin flips over any `2^i` values of `K` in a row (`TM.FairShare`), so exactly half of the starts halt at the end
of the wall (`share`), and both endings occur for every wall (`both_ends`).
-/

namespace H155226.Share

open TM FairShare

/-- The supply is `2 a + j`. -/
def W : Walk where
  q := 2
  p := 3
  A := fun f r => f % 2 + if r = 0 then 1 else 3
  out := fun f r => if f / 2 = 0 then .fin (if r = 0 then 0 else 1) else .run (2 * (f / 2 - 1) + if r = 0 then 0 else 1)
  hq := by decide

def C (f K : Nat) : Config := enc ⟨f / 2, K, f % 2⟩

/-- Ending 0: the machine halts.  Ending 1: a new epoch starts. -/
def G : Nat → Config → Prop
  | 0, c => Halts trans c
  | _, c => ∃ A, Star trans c (encE A)

theorem G_pre (e : Nat) (c c' : Config) (h : Star trans c c') (h' : G e c') : G e c := by
  match e with
  | 0 => exact Halts.pre h h'
  | e + 1 => obtain ⟨z, h'⟩ := h'; exact ⟨z, h.trans h'⟩

theorem go {M M' : MC} (h : mstep M = some M') : Star trans (enc M) (enc M') :=
  let ⟨n, _, hn⟩ := mstep_sound M M' h; ⟨n, hn⟩

theorem step (f K : Nat) : Does trans C G (C f K) (W.adv (.run f, K)) := by
  have hf : f % 2 = 0 ∨ f % 2 = 1 := by omega
  generalize ha : f / 2 = a
  rcases Nat.mod_two_eq_zero_or_one K with hK | hK <;> rcases a with _ | a <;>
    simp only [Walk.adv, W, hK, ha, Does, C, ite_true, ite_false, Nat.add_one_ne_zero]
  · exact mstep_halt _ (by simp [mstep, hK])
  · rw [show (2 * (a + 1 - 1) + 0) / 2 = a by omega, show (2 * (a + 1 - 1) + 0) % 2 = 0 by omega]
    refine go ?_
    simp only [mstep, hK, ite_true, Option.some.injEq, MC.mk.injEq, true_and, and_true]; omega
  · exact ⟨_, go (M' := ⟨2 * (f % 2 + 3 * (K / 2)) + 7, 0, 1⟩) (by simp [mstep, hK])⟩
  · rw [show (2 * (a + 1 - 1) + 1) / 2 = a by omega, show (2 * (a + 1 - 1) + 1) % 2 = 1 by omega]
    refine go ?_
    simp only [mstep, hK, ite_false, Nat.one_ne_zero, Option.some.injEq, MC.mk.injEq, true_and, and_true]; omega

theorem cnt_half (e : Nat) (he : e = 0 ∨ e = 1) : ∀ i f, f / 2 + 1 ≤ i → 2 * W.cnt e i (.run f) = 2 ^ i
  | i + 1, f, h => by
    by_cases h0 : f / 2 = 0
    · have : W.cnt e (i + 1) (.run f) = 2 ^ i := by
        rcases he with rfl | rfl <;> cases i <;> simp [Walk.cnt, S, W, show f < 2 by omega]
      rw [this, Nat.pow_succ]; omega
    · have : W.cnt e (i + 1) (.run f) = W.cnt e i (.run (2 * (f / 2 - 1) + 0)) + W.cnt e i (.run (2 * (f / 2 - 1) + 1)) := by
        simp [Walk.cnt, S, W, show ¬ f < 2 by omega]
      have h₁ := cnt_half e he i (2 * (f / 2 - 1) + 0) (by omega)
      have h₂ := cnt_half e he i (2 * (f / 2 - 1) + 1) (by omega)
      rw [this, Nat.pow_succ]; omega

/-- **Exactly half**: of any `2^i` values of `K` in a row (`i > a`), half halt at the end of a wall of `a` cells, and half
build a new wall. -/
theorem share (i a j β : Nat) (hj : j < 2) (ha : a + 1 ≤ i) :
    2 * S (2 ^ i) (fun t => ind 0 (W.advs i (.run (2 * a + j), t + β)).1) = 2 ^ i ∧
    2 * S (2 ^ i) (fun t => ind 1 (W.advs i (.run (2 * a + j), t + β)).1) = 2 ^ i := by
  have c := fun e => count (W := W) (fair_two rfl rfl) e i (2 * a + j) β
  have h : ∀ e, e = 0 ∨ e = 1 → 2 * S (2 ^ i) (fun t => ind e (W.advs i (.run (2 * a + j), t + β)).1) = 2 ^ i :=
    fun e he => (congrArg (2 * ·) (c e)).trans (cnt_half e he i (2 * a + j) (by omega))
  exact ⟨h 0 (.inl rfl), h 1 (.inr rfl)⟩

theorem fate (e i f K : Nat) (h : (W.advs i (.run f, K)).1 = .fin e) : G e (C f K) := by
  have := follow G_pre step i f K
  revert h this
  generalize W.advs i (.run f, K) = x
  obtain ⟨d, n⟩ := x
  rintro rfl h
  exact h

/-- **Both endings occur for every wall**: from `(a, K, j)` the machine halts for some `K` and builds a new wall for
another, and such `K` exist above every bound. -/
theorem both_ends (a j β : Nat) (hj : j < 2) : (∃ K, β ≤ K ∧ Halts trans (enc ⟨a, K, j⟩)) ∧
    ∃ K, β ≤ K ∧ ∃ A, Star trans (enc ⟨a, K, j⟩) (encE A) := by
  have hp : 0 < 2 ^ (a + 1) := Nat.pow_pos (by decide)
  have eC : ∀ K, C (2 * a + j) K = enc ⟨a, K, j⟩ := by
    intro K; rw [C, show (2 * a + j) / 2 = a by omega, show (2 * a + j) % 2 = j by omega]
  have get : ∀ e, e = 0 ∨ e = 1 → ∃ K, β ≤ K ∧ G e (enc ⟨a, K, j⟩) := by
    intro e he
    have := cnt_half e he (a + 1) (2 * a + j) (by omega)
    obtain ⟨t, -, h⟩ := some_start (W := W) (fair_two rfl rfl) (e := e) (k := a + 1) (f := 2 * a + j) β (by omega)
    exact ⟨_, Nat.le_add_left _ _, eC _ ▸ fate e _ _ _ h⟩
  exact ⟨get 0 (.inl rfl), get 1 (.inr rfl)⟩

end H155226.Share
