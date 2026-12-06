import Machine
import Blank
import HaltPred

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: every halt goes through a "long P2" window

The machine halts only from `B> 1 1 1` (`HaltPred.lean`). This file shows, for every tape and kernel-checked,
that a `1 1 1` window can only ever be met that way if it was written by one particular transition in one
particular left context.

* A `1 1 1` window is harmless when it lies left of the head (the head re-enters it moving left, in A, C or D,
  and erases it), and when the head stands on it in a state that erases it on the next step. All but one way of
  writing a window leave it in one of these two positions (`Good`, preserved by every step except one).
* The exception, **P2**: C reads 0 at cell `a` while `a+1`, `a+2` hold 1, writes 1 and walks off to the left.
  The window then lies right of the head, and what happens to it depends on how the head comes back.
* When the cell three to the left of `a` is 0 ("short P2"), the head comes back after 8 steps in state C on the
  window's first cell, which is again a harmless position (`short_p2`).
* So a run that halts must reach a **long P2**: `C` on cell `a` reading `0`, cells `a+1, a+2` = `1 1`, and to the
  left `a-1, a-2, a-3` = `1, 0, 1` (`halts_needs_long_p2`).

In the run from blank tape long P2s are rare (2 in the first 3·10^10 steps, at steps 114,227,730 and 994,668,576,
both right after a left-end visit) and in every one seen so far the head comes back in C (see the README, "Every halt goes through a long P2 window").
What remains open is exactly that: after a long P2 the head comes back to `a` in C.
-/

namespace H122751

open TM

/-- A `1 1 1` window starting at cell `k` of the stream `t`. -/
def W3 (t : Tape) (k : Nat) : Prop := t k = true ∧ t (k + 1) = true ∧ t (k + 2) = true

/-- The invariant: no window right of the head; a window under the head only in a state that erases it;
E has a 0 on its left and does not stand on `1 1`; F reads 0; C either has a 0 at `r 1` or `1 0` on its left. -/
structure Good (c : Config) : Prop where
  right : ∀ k, ¬ W3 c.r (k + 1)
  at0 : W3 c.r 0 → c.st = .A ∨ c.st = .C ∨ c.st = .D
  atm1 : c.l 0 = true → c.r 0 = true → c.r 1 = true → c.st ≠ .E ∧ c.st ≠ .F
  fF : c.st = .F → c.r 0 = false
  fE : c.st = .E → c.l 0 = false ∧ (c.r 0 = false ∨ c.r 1 = false)
  fC : c.st = .C → c.r 1 = false ∨ (c.l 0 = true ∧ c.l 1 = false)

/-- P2: C reads 0 with `1 1` to its right (the step writes a `1 1 1` window and moves left). -/
def P2 (c : Config) : Prop := c.st = .C ∧ c.r 0 = false ∧ c.r 1 = true ∧ c.r 2 = true

theorem good_init : Good init := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [W3, init, TM.blankCfg, TM.blank]

theorem good_no_halt (c : Config) (hg : Good c) : step c ≠ none := by
  intro h
  rw [step_none_iff] at h
  have := hg.fF h.1
  rw [h.2] at this; exact absurd this (by decide)

theorem right_R (r : Tape) (hR : ∀ k, ¬ W3 r (k + 1)) : ∀ k, ¬ W3 (TM.tail r) (k + 1) :=
  fun k h => hR (k + 1) h

theorem right_L (a w : Bool) (r : Tape) (hR : ∀ k, ¬ W3 r (k + 1)) (h : ¬ (w = true ∧ r 1 = true ∧ r 2 = true)) :
    ∀ k, ¬ W3 (TM.cons a (TM.cons w (TM.tail r))) (k + 1)
  | 0 => h
  | j + 1 => hR j

/-- `Good` is kept by every step except a P2 step. -/
theorem good_step (c c' : Config) (hg : Good c) (hp : ¬ P2 c) (hs : step c = some c') : Good c' := by
  obtain ⟨l, r, s⟩ := c
  obtain ⟨hR, h0, hm1, hF, hE, hC⟩ := hg
  have hR0 : ¬ (r 1 = true ∧ r 2 = true ∧ r 3 = true) := hR 0
  simp only [P2] at hp
  simp only [W3] at h0
  cases s <;> cases hr0 : r 0 <;> simp [step, TM.step, trans, hr0] at hs <;> subst hs <;>
    first
    | (refine ⟨right_R r hR, ?_, ?_, ?_, ?_, ?_⟩)
    | (refine ⟨right_L _ _ r hR (by simp_all), ?_, ?_, ?_, ?_, ?_⟩)
  all_goals (simp only [W3, TM.cons, TM.tail])
  all_goals (try simp_all)
  all_goals (cases h1 : r 1 <;> simp_all)

/-- Short P2 (the cell three to the left is 0): after 8 steps C stands on the window's first cell, a harmless
position again.  The run: `C0 A1 D0 B0 C0 A0 B1 E0`. -/
theorem short_p2_steps (l r : Tape) (h0 : r 0 = false) (hl0 : l 0 = true) (hl1 : l 1 = false) (hl2 : l 2 = false) :
    steps 8 ⟨l, r, .C⟩ = some ⟨TM.cons true (TM.cons false (TM.cons true (TM.tail (TM.tail (TM.tail l))))),
      TM.cons true (TM.tail r), .C⟩ := by
  simp [steps, TM.steps, TM.step, trans, h0, hl0, hl1, hl2, TM.cons, TM.tail]

theorem short_p2 (c : Config) (hg : Good c) (hp : P2 c) (h2 : c.l 2 = false) :
    ∃ c', steps 8 c = some c' ∧ Good c' := by
  obtain ⟨l, r, s⟩ := c
  obtain ⟨hs, h0, h1, h2'⟩ := hp
  simp only at hs h0 h1 h2' h2; subst hs
  have hl : l 0 = true ∧ l 1 = false := by
    rcases hg.fC rfl with h | h
    · simp only at h; rw [h1] at h; exact absurd h (by decide)
    · exact h
  refine ⟨_, short_p2_steps l r h0 hl.1 hl.2 h2, ?_⟩
  obtain ⟨hR, _, _, _, _, _⟩ := hg
  refine ⟨fun k => hR k, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [W3, TM.cons, TM.tail]

/-- Long P2: C reads 0 at `a`, `1 1` at `a+1, a+2`, and `1 0 1` at `a-1, a-2, a-3`. -/
def LongP2 (c : Config) : Prop := P2 c ∧ c.l 0 = true ∧ c.l 1 = false ∧ c.l 2 = true

theorem steps_some_le (a b : Nat) (c c' : Config) (h : steps (a + b) c = some c') : steps a c ≠ none := by
  obtain ⟨d, hd, _⟩ := steps_split a b c c' h
  show TM.steps trans a c ≠ none
  rw [hd]; exact Option.some_ne_none d

theorem steps_succ' (n : Nat) (c c1 : Config) (h : step c = some c1) : steps (n + 1) c = steps n c1 :=
  TM.steps_succ_of_step trans n h

theorem steps_add_eq (m k : Nat) (c c8 : Config) (h8 : steps k c = some c8) : steps (m + k) c = steps m c8 := by
  induction k generalizing c with
  | zero => simp [steps, TM.steps] at h8; subst h8; rfl
  | succ k ih =>
    cases hs : step c with
    | none => simp [steps, TM.steps, step] at h8 hs; simp [hs] at h8
    | some c1 =>
      rw [show m + (k + 1) = (m + k) + 1 by omega, steps_succ' _ c c1 hs]
      rw [steps_succ' _ c c1 hs] at h8
      exact ih c1 h8

/-- From a `Good` configuration, the run cannot stop within `n` steps unless it meets a long P2 first. -/
theorem good_run (n : Nat) : ∀ c : Config, Good c → (∀ m < n, ∀ d, steps m c = some d → ¬ LongP2 d) →
    steps n c ≠ none := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c hg hno
  rcases n with _ | n
  · simp [steps, TM.steps]
  by_cases hp : P2 c
  · have hl : c.l 0 = true ∧ c.l 1 = false := by
      rcases hg.fC hp.1 with h | h
      · rw [hp.2.2.1] at h; exact absurd h (by decide)
      · exact h
    cases h2 : c.l 2
    · obtain ⟨c8, h8, hg8⟩ := short_p2 c hg hp h2
      by_cases hn : n + 1 ≤ 8
      · obtain ⟨k, hk⟩ : ∃ k, 8 = (n + 1) + k := ⟨8 - (n + 1), by omega⟩
        rw [hk] at h8; exact steps_some_le _ _ _ _ h8
      · obtain ⟨k, hk⟩ : ∃ k, n + 1 = 8 + k := ⟨n + 1 - 8, by omega⟩
        rw [hk, show 8 + k = k + 8 by omega, steps_add_eq k 8 c c8 h8]
        exact ih k (by omega) c8 hg8 (fun m hm d hd => hno (m + 8) (by omega) d
          (by rw [show m + 8 = m + 8 from rfl, steps_add_eq m 8 c c8 h8]; exact hd))
    · exact absurd ⟨hp, hl.1, hl.2, h2⟩ (hno 0 (by omega) c rfl)
  · have hne := good_no_halt c hg
    obtain ⟨c1, h1⟩ := Option.ne_none_iff_exists'.mp hne
    rw [steps_succ' n c c1 h1]
    exact ih n (by omega) c1 (good_step c c1 hg hp h1) (fun m hm d hd => hno (m + 1) (by omega) d (by rw [steps_succ' m c c1 h1]; exact hd))


/-- **The reduction.** If the machine halts from blank tape, its run reaches a long P2: C on a 0 with `1 1` to its
right and `1 0 1` (nearest first) to its left. So the no-`111` question is only about long P2 windows. -/
theorem halts_needs_long_p2 (h : HaltsFromBlank) : ∃ n c, steps n init = some c ∧ LongP2 c := by
  obtain ⟨n, c', hc', hstop⟩ := h
  have hnone : steps (n + 1) init = none := by
    show TM.steps trans (n + 1) init = none
    rw [show n + 1 = n + 1 from rfl]
    have := steps_add_eq 1 n init c' hc'
    rw [show 1 + n = n + 1 by omega] at this
    rw [show TM.steps trans (n + 1) init = steps (n + 1) init from rfl, this]
    simp [steps, TM.steps, hstop]
  refine Classical.byContradiction fun hno => ?_
  exact good_run (n + 1) init good_init
    (fun m _ d hd hl => hno ⟨m, d, hd, hl⟩) hnone

/-- The same as a statement about never halting: if no long P2 is ever reached, the machine never halts. -/
theorem not_halts_of_no_long_p2 (h : ∀ n c, steps n init = some c → ¬ LongP2 c) : ¬ HaltsFromBlank :=
  fun hh => by obtain ⟨n, c, h1, h2⟩ := halts_needs_long_p2 hh; exact h n c h1 h2

end H122751
