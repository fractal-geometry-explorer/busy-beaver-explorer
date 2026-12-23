import DMMap

/-!
# Five of the six halting cases of DeepMind's map never occur

`DM.next` returns `none` in six cases: `E true 0 0 0`, `E true 1 b c`, `E true 0 1 c`, `E false 1 b c`,
`E false a b c` with `a` odd and at least 5, and (through `enterF_c0`) `F_even d 0 1 c`.  The states of the orbit
satisfy `Good`, which rules out all of them except `E true 1 b c`.  So the machine halts from blank tape if and
only if the orbit reaches a state `E true 1 b c` (`halts_iff_E1`): the tape `0^∞ E> 0 0 1 0 1^b 0 1^c 0^∞`.

The invariant was found with `tools/py/smtinv` (which proposes a much longer, class-by-class form) and
simplified by hand.
-/

set_option autoImplicit false

namespace H25239

open DM

/-- What the orbit's states satisfy: an `E false` state has an even first block of at least 2 cells, an `E true`
state a nonempty one, and an `F_even` state with nothing left to sweep (`k = 0`) has `b ≥ 2`, or `b = 0` and
`c ≠ 1`. -/
def Good : State → Prop
  | .E false a _ _ => a % 2 = 0 ∧ 2 ≤ a
  | .E true a _ _ => 1 ≤ a
  | .F_even _ k b c => k = 0 → (2 ≤ b ∨ (b = 0 ∧ c ≠ 1))

theorem good_mkE {m : Nat} (b c : Nat) (h : m % 2 = 1 ∨ 2 ≤ m) : Good (mkE m b c) := by
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · have : decide (m % 2 = 1) = false := by simp [h0]
    simp only [mkE, this, Good]; omega
  · have : decide (m % 2 = 1) = true := by simp [h1]
    simp only [mkE, this, Good]; omega

theorem good_F {d k b c : Nat} (h : k = 0 → (2 ≤ b ∨ (b = 0 ∧ c ≠ 1))) : Good (.F_even d k b c) := h
theorem good_Et {a b c : Nat} (h : 1 ≤ a) : Good (.E true a b c) := h

/-- Closes a goal `Good t` for an explicit `t`. -/
macro "good" : tactic =>
  `(tactic| first
    | exact good_F (by omega)
    | exact good_Et (by omega)
    | exact good_mkE _ _ (by omega))

theorem enterF_d0_good {a b c : Nat} {t : State} (ha : a % 2 = 0 ∧ 2 ≤ a) (e : enterF_d0 a b c = some t) :
    Good t := by
  simp only [enterF_d0, ha.1, if_true] at e
  cases e; good

theorem enterF_d1_good {a b c : Nat} {t : State} (ha : 1 ≤ a) (e : enterF_d1 a b c = some t) : Good t := by
  simp only [enterF_d1] at e
  repeat' split at e
  all_goals (cases e <;> good)

theorem enterF_c0_good {d a b : Nat} {t : State} (ha : 2 ≤ a) (e : enterF_c0 d a b = some t) : Good t := by
  simp only [enterF_c0] at e
  repeat' split at e
  all_goals (cases e <;> good)

/-- `Good` is kept by `next`. -/
theorem next_good : ∀ (s t : State), Good s → next s = some t → Good t
  | .E false a b c, t, h, e => enterF_d0_good h (by simpa only [next] using e)
  | .E true 0 _ _, _, h, _ => absurd h (by simp [Good])
  | .E true (a + 1) b c, t, _, e => enterF_d1_good (Nat.succ_le_succ (Nat.zero_le a)) (by simpa only [next] using e)
  | .F_even d 0 0 0, t, _, e => by simp only [next] at e; cases e; good
  | .F_even d 0 0 (c + 1), t, h, e => by
      have := h rfl
      simp only [next] at e; cases e; good
  | .F_even d 0 (b + 1) c, t, h, e =>
      enterF_c0_good (show 2 ≤ b + 1 by have := h rfl; omega) (by simpa only [next] using e)
  | .F_even 0 1 b c, t, _, e => by simp only [next] at e; cases e; good
  | .F_even 1 1 b c, t, _, e => by simp only [next] at e; cases e; good
  | .F_even (d + 2) 1 b c, t, _, e => by simp only [next] at e; cases e; good
  | .F_even d (k + 2) b c, t, _, e => by simp only [next] at e; cases e; good

theorem enterF_d0_some {a b c : Nat} (ha : a % 2 = 0) : enterF_d0 a b c ≠ none := by
  simp [enterF_d0, ha]

theorem enterF_d1_none {a b c : Nat} (_ha : 1 ≤ a) (e : enterF_d1 a b c = none) : a = 1 := by
  simp only [enterF_d1] at e
  repeat' split at e
  all_goals first | assumption | cases e

theorem enterF_c0_some {d a b : Nat} (ha : 2 ≤ a) : enterF_c0 d a b ≠ none := by
  intro e
  simp only [enterF_c0] at e
  repeat' split at e
  all_goals first | omega | cases e

/-- A good state where `next` stops is `E true 1 b c`. -/
theorem next_none : ∀ (s : State), Good s → next s = none → ∃ b c, s = .E true 1 b c
  | .E false a b c, h, e => absurd (by simpa only [next] using e) (enterF_d0_some h.1)
  | .E true 0 _ _, h, _ => absurd h (by simp [Good])
  | .E true (a + 1) b c, _, e => by
      have h1 : a + 1 = 1 := enterF_d1_none (Nat.succ_le_succ (Nat.zero_le a)) (by simpa only [next] using e)
      exact ⟨b, c, by rw [h1]⟩
  | .F_even d 0 0 0, _, e => by simp only [next] at e; cases e
  | .F_even d 0 0 (c + 1), _, e => by simp only [next] at e; cases e
  | .F_even d 0 (b + 1) c, h, e =>
      absurd (by simpa only [next] using e) (enterF_c0_some (show 2 ≤ b + 1 by have := h rfl; omega))
  | .F_even 0 1 b c, _, e => by simp only [next] at e; cases e
  | .F_even 1 1 b c, _, e => by simp only [next] at e; cases e
  | .F_even (d + 2) 1 b c, _, e => by simp only [next] at e; cases e
  | .F_even d (k + 2) b c, _, e => by simp only [next] at e; cases e

theorem start_good : Good start := by simp only [start, Good]; omega

/-- Every state of the orbit is good. -/
theorem orbit_good : ∀ (n : Nat) (s : State), DM.orbit n = some s → Good s
  | 0, s, h => by simp only [DM.orbit] at h; cases h; exact start_good
  | n + 1, s, h => by
      simp only [DM.orbit] at h
      cases hn : DM.orbit n with
      | none => rw [hn] at h; exact absurd h (by simp)
      | some u => rw [hn] at h; exact next_good u s (orbit_good n u hn) h

/-- If the orbit stops, it has reached a state `E true 1 b c`. -/
theorem orbit_none : ∀ (n : Nat), DM.orbit n = none → ∃ m b c, DM.orbit m = some (.E true 1 b c)
  | 0, h => by simp only [DM.orbit] at h; exact absurd h (by simp)
  | n + 1, h => by
      cases hn : DM.orbit n with
      | none => exact orbit_none n hn
      | some u =>
          simp only [DM.orbit, hn] at h
          obtain ⟨b, c, rfl⟩ := next_none u (orbit_good n u hn) h
          exact ⟨n, b, c, hn⟩

/-- **One halting case.**  The machine halts from blank tape if and only if the orbit of DeepMind's map reaches a
state `E true 1 b c`. -/
theorem halts_iff_E1 : HaltsFromBlank ↔ ∃ n b c, DM.orbit n = some (.E true 1 b c) := by
  rw [deepmind_halts_iff]
  constructor
  · rintro ⟨n, hn⟩
    cases h : DM.orbit n with
    | none => exact orbit_none n h
    | some u => rw [h] at hn; exact absurd hn (by simp)
  · rintro ⟨n, b, c, h⟩
    exact ⟨n + 1, by simp [DM.orbit, h, next, enterF_d1]⟩

end H25239
