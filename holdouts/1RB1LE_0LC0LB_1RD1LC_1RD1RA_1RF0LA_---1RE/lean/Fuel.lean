import DMMap
import TM.FuelRun

/-!
# The fourth epoch lasts for more than 10^1138 rounds

`A 1 c d` is the start of a round, and `cyc` is the round: `d ≥ 3` loses 2 (c even) or 3 (c odd) and `c` grows by at least
3/2.  After 6,479 rounds the machine is in its fourth epoch with a countdown `d ≥ 1.14 * 10^1138`, and only a small `d` can
end the epoch (`TM.FuelRun`).
-/

namespace H89542

open TM DM

/-- The state is on the run from blank tape. -/
def On (s : State) : Prop := ∃ n, steps n init = some (enc s)

theorem on_next {s : State} {a c d : Nat} (h : On s) (hs : ∀ x, s ≠ .Run x) (hn : next s = some (.A a c d)) :
    On (.A a c d) := by
  obtain ⟨n, h⟩ := h
  have hr : Rel s (enc s) := by
    cases s with
    | A => rfl
    | Run x => exact absurd rfl (hs x)
  have hl := step_rel s _ hr
  rw [hn] at hl
  obtain ⟨c', ⟨m, hm⟩, hc⟩ := hl
  simp only [Rel] at hc
  rw [hc] at hm
  exact ⟨_, steps_seq trans h hm⟩

theorem slide (r d : Nat) : ∀ i c, On (.A (2 * i + r) c d) → On (.A r (c + i) d) := by
  intro i
  induction i with
  | zero => intro c h; simpa using h
  | succ i ih =>
    intro c h
    have h₁ : On (.A (2 * i + r) (c + 1) d) := by
      refine on_next h (fun _ => by simp) ?_
      rw [show 2 * (i + 1) + r = 2 * i + r + 2 by omega]; rfl
    have h₂ := ih _ h₁
    rw [show c + 1 + i = c + (i + 1) by omega] at h₂
    exact h₂

theorem even_round {c d : Nat} (hc : c % 2 = 0) (h : On (.A 1 c (d + 2))) : On (.A 1 (3 * (c / 2) + 3) d) := by
  have h₁ : On (.A (3 * c + 7) 0 d) := on_next h (fun _ => by simp) (by simp [next, hc])
  have h₂ := slide 1 d (3 * (c / 2) + 3) 0 (by rw [show 2 * (3 * (c / 2) + 3) + 1 = 3 * c + 7 by omega]; exact h₁)
  rw [Nat.zero_add] at h₂; exact h₂

theorem odd_half {c d : Nat} (hc : c % 2 = 1) (h : On (.A 1 c (d + 2))) : On (.A 0 (3 * (c / 2) + 4) (d + 1)) := by
  have h₁ : On (.A (3 * c + 5) 0 (d + 1)) := on_next h (fun _ => by simp) (by simp [next, hc])
  have h₂ := slide 0 (d + 1) (3 * (c / 2) + 4) 0 (by rw [show 2 * (3 * (c / 2) + 4) + 0 = 3 * c + 5 by omega]; exact h₁)
  rw [Nat.zero_add] at h₂; exact h₂

theorem odd_round {c d : Nat} (hc : c % 2 = 1) (h : On (.A 1 c (d + 3))) : On (.A 1 (3 * (c / 2) + 5) d) := by
  have h₁ : On (.A (2 * (3 * (c / 2) + 4) + 1) 1 d) := on_next (odd_half hc h) (fun _ => by simp) rfl
  have h₂ := slide 1 d _ 1 h₁
  rw [show 1 + (3 * (c / 2) + 4) = 3 * (c / 2) + 5 by omega] at h₂; exact h₂

theorem odd_round_two {c : Nat} (hc : c % 2 = 1) (h : On (.A 1 c 2)) : On (.A 1 (3 * (c / 2) + 4) 0) := by
  have h₁ : On (.A (2 * (3 * (c / 2) + 4) + 1) 0 0) := on_next (odd_half (d := 0) hc h) (fun _ => by simp) rfl
  have h₂ := slide 1 0 _ 0 h₁
  rw [Nat.zero_add] at h₂; exact h₂

/-- The start of a new epoch. -/
theorem fresh {d : Nat} (h : On (.A 2 0 (d + 2))) : On (.A 1 2 d) := by
  have h₁ : On (.A 0 1 (d + 2)) := on_next h (fun _ => by simp) rfl
  have h₂ : On (.A 3 1 d) := on_next h₁ (fun _ => by simp) rfl
  exact on_next h₂ (fun _ => by simp) rfl

/-- One round from `A 1 c d`; `none` at the end of an epoch that starts no new one. -/
def cyc (s : Nat × Nat) : Option (Nat × Nat) :=
  let c := s.1
  let d := s.2
  if c % 2 = 0 then
    if 2 ≤ d then some (3 * (c / 2) + 3, d - 2) else if d = 1 then some (2, 3 * c + 4) else none
  else
    if 3 ≤ d then some (3 * (c / 2) + 5, d - 3) else if d = 2 then some (3 * (c / 2) + 4, 0) else
      if d = 0 then some (2, 3 * c + 2) else none

theorem on_cyc {s s' : Nat × Nat} (h : On (.A 1 s.1 s.2)) (hc : cyc s = some s') : On (.A 1 s'.1 s'.2) := by
  obtain ⟨c, d⟩ := s
  simp only [cyc] at hc
  simp only at h
  split at hc
  · next he =>
    split at hc
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      cases hc; exact even_round he h
    · split at hc
      · next h1 => subst h1; cases hc; exact fresh (on_next h (fun _ => by simp) (by simp [next, he]))
      · cases hc
  · next he =>
    have ho : c % 2 = 1 := by omega
    split at hc
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
      cases hc; exact odd_round ho h
    · split at hc
      · next h1 => subst h1; cases hc; exact odd_round_two ho h
      · split at hc
        · next h1 => subst h1; cases hc; exact fresh (on_next h (fun _ => by simp) (by simp [next, ho]))
        · cases hc

def cycs : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, s => some s
  | n + 1, s => match cyc s with
    | some s' => cycs n s'
    | none => none

theorem on_cycs : ∀ n s s', On (.A 1 s.1 s.2) → cycs n s = some s' → On (.A 1 s'.1 s'.2) := by
  intro n
  induction n with
  | zero => intro s s' h hc; cases hc; exact h
  | succ n ih =>
    intro s s' h hc
    simp only [cycs] at hc
    split at hc
    · next h₁ => exact ih _ _ (on_cyc h h₁) hc
    · cases hc

/-- Blank tape reaches `A 1 1 0`. -/
theorem on_start : On (.A 1 1 0) := by
  have h₀ : On (.A 2 0 1) := ⟨12, blank_A.trans (congrArg some (by tape_eq))⟩
  have h₁ : On (.A 0 1 1) := on_next h₀ (fun _ => by simp) rfl
  have h₂ : On (.A 3 0 0) := on_next h₁ (fun _ => by simp) rfl
  exact on_next h₂ (fun _ => by simp) rfl

/-- The rounds inside an epoch. -/
def Mid (s : Nat × Nat) : Prop := 3 ≤ s.1 ∧ On (.A 1 s.1 s.2)

theorem mid_step (s : Nat × Nat) (h : Mid s) (hf : 3 ≤ s.2) :
    ∃ s', Mid s' ∧ s.2 ≤ s'.2 + 3 ∧ 3 * s.1 ≤ 2 * s'.1 := by
  obtain ⟨c, d⟩ := s
  obtain ⟨hc, h⟩ := h
  simp only at hc h hf
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
  rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with hp | hp
  · exact ⟨(3 * (c / 2) + 3, d + 1), ⟨by simp only; omega, even_round (d := d + 1) hp h⟩, by simp only; omega,
      by simp only; omega⟩
  · exact ⟨(3 * (c / 2) + 5, d), ⟨by simp only; omega, odd_round hp h⟩, by simp only; omega, by simp only; omega⟩

theorem rep_tf_even (s : Tape) : ∀ n i, i < n → rep n [true, false] s (2 * i) = true := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    match i with
    | 0 => rfl
    | i + 1 => exact ih i (by omega)

theorem mid_time (s : Nat × Nat) (h : Mid s) : ∃ c, steps s.1 init = some c := by
  obtain ⟨c, d⟩ := s
  obtain ⟨hc, n, hn⟩ := h
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 3 := ⟨c - 3, by simp only at hc; omega⟩
  have h₁ : (enc (.A 1 (c + 3) d)).r (2 * c + 3 + 1) = true := by
    rw [show 2 * c + 3 + 1 = 2 * (c + 2) by omega]
    exact rep_tf_even _ (c + 3) (c + 2) (by omega)
  obtain ⟨x, hx⟩ := FuelRun.time_right hn h₁
  rw [show 2 * c + 3 = c + 3 + c by omega] at hx
  exact TM.steps_le trans hx

def good : Option (Nat × Nat) → Bool
  | some (c, d) => decide (3 ≤ c) && decide (114 * 10 ^ 1136 ≤ d)
  | none => false

set_option maxRecDepth 100000 in
theorem good_6479 : good (cycs 6479 (1, 0)) = true := by decide +kernel

/-- **No halt in the first `2^(2 * 10^1137)` steps** (kernel). -/
theorem no_halt_fuel : ∃ c, steps (2 ^ (2 * 10 ^ 1137)) init = some c := by
  have hg := good_6479
  cases hc : cycs 6479 (1, 0) with
  | none => rw [hc] at hg; cases hg
  | some s =>
    rw [hc] at hg
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hs : Mid s := ⟨hg.1, on_cycs _ _ _ on_start hc⟩
    exact FuelRun.burn_steps (tr := trans) (q₀ := St.A) (R := Mid) (size := fun s => s.1) (fuel := fun s => s.2)
      (d := 3) (p := 3) (q := 2) (a := 7) (b := 12) mid_step mid_time (by decide) (by decide) hs
      (Nat.le_trans (by decide) hg.1)
      _ (31 * 10 ^ 1135) (Nat.le_trans (by decide +kernel) hg.2) (by decide +kernel)

#print axioms no_halt_fuel

end H89542
