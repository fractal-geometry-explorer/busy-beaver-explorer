import Orbit

/-!
# How long one rebuild takes: 1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---

The files up to `Orbit.lean` say that the machine gets from one V = 0 moment to the next, not how long it takes.  A
rebuild of an even counter ends with V running down from its largest value, and every tick is
at least one step.  So from such a moment with n digits the machine runs for at least 2^n steps (`even_lasts`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace H163594

open TM

local notation "rf" => List.replicate

/-! ## Every tick takes a step -/

theorem app_at (w : List Bool) (s : Tape) : app w s w.length = s 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.length_cons]; exact ih

/-- A tick changes the lowest digit of V, so the configurations differ. -/
theorem tick_ne (H u v u' : List Bool) (hv : true ∈ v) (L R : Tape) :
    tcfg H u v L R ≠ tcfg H u' (dec v) L R := by
  intro e
  have e2 := congrArg (fun c : Config => c.r H.length) e
  simp only [tcfg, app_at] at e2
  cases v with
  | nil => simp at hv
  | cons b v => cases b <;> simp [dec, encV, dV, app, cons] at e2

theorem tick_ge (H : List Bool) (hH : IsHdr H) (u v : List Bool) (hu : false ∈ u) (hv : true ∈ v) (L R : Tape) :
    ∃ s, 1 ≤ s ∧ steps s (tcfg H u v L R) = some (tcfg H (inc u) (dec v) L R) := by
  obtain ⟨s, hs⟩ := tick H hH u v hu hv L R
  cases s with
  | zero => simp only [steps, TM.steps, Option.some.injEq] at hs; exact absurd hs (tick_ne H u v _ hv L R)
  | succ s => exact ⟨s + 1, by omega, hs⟩

theorem ticks_ge (H : List Bool) (hH : IsHdr H) (L R : Tape) :
    ∀ (k : Nat) (u v : List Bool), (∀ m < k, false ∈ itr inc m u ∧ true ∈ itr dec m v) →
      ∃ s, k ≤ s ∧ steps s (tcfg H u v L R) = some (tcfg H (itr inc k u) (itr dec k v) L R)
  | 0, u, v, _ => ⟨0, Nat.le_refl _, rfl⟩
  | k + 1, u, v, h => by
    obtain ⟨s₁, g₁, h₁⟩ := tick_ge H hH u v (h 0 (by omega)).1 (h 0 (by omega)).2 L R
    obtain ⟨s₂, g₂, h₂⟩ := ticks_ge H hH L R k (inc u) (dec v) (fun m hm => by
      have := h (m + 1) (by omega)
      simpa [itr] using this)
    exact ⟨s₁ + s₂, by omega, steps_seq trans h₁ (by simpa [itr] using h₂)⟩

/-- `phase` (`Phase.lean`) with its number of steps: `k` ticks take at least `k` steps. -/
theorem phase_ge (H : List Bool) (hH : IsHdr H) (u v : List Bool) (L R : Tape) (k : Nat)
    (hk : k ≤ val v) (hu : val u + k < 2 ^ u.length) :
    ∃ u' v' s, k ≤ s ∧ steps s (tcfg H u v L R) = some (tcfg H u' v' L R) ∧
      u'.length = u.length ∧ v'.length = v.length ∧ val u' = val u + k ∧ val v' + k = val v := by
  obtain ⟨s, hg, hs⟩ := ticks_ge H hH L R k u v (fun m hm => by
    obtain ⟨a1, a2⟩ := iter_inc u m (by omega)
    obtain ⟨b1, b2⟩ := iter_dec v m (by omega)
    exact ⟨mem_false_of_lt _ (by rw [a1, a2]; omega), mem_true_of_pos _ (by omega)⟩)
  obtain ⟨a1, a2⟩ := iter_inc u k hu
  obtain ⟨b1, b2⟩ := iter_dec v k hk
  exact ⟨_, _, s, hg, hs, a2, b2, a1, b1⟩

/-- The machine runs for at least `k` steps from `c`. -/
def Lasts (k : Nat) (c : Config) : Prop := ∃ s, k ≤ s ∧ ∃ c', steps s c = some c'

theorem Lasts.after {k : Nat} {c c' : Config} : Reach c c' → Lasts k c' → Lasts k c
  | ⟨s, h⟩, ⟨t, ht, d, hd⟩ => ⟨s + t, by omega, d, steps_seq trans h hd⟩

/-- **A rebuild of an even counter with m digits of V lasts at least 2^m steps.** -/
theorem even_lasts (m : Nat) (R : List Bool) (hm : 1 ≤ m) (hL : R.length ≤ m) :
    Lasts (2 ^ m) (mcfg (false :: R) m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hS := step_start_0 n R blank blank
  rw [cons_false_blank] at hS
  refine Lasts.after hS ?_
  have hr := val_replicate_true (n + 2)
  have h1 := val_lt R
  have h3 : 2 ^ R.length ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) hL
  have hz : val (false :: false :: rf (n + 2) true) = 4 * val (rf (n + 2) true) := by simp only [val]; simp; omega
  have e4 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
  have hp := Nat.two_pow_pos (n + 1)
  have e7 : 2 ^ (n + 1 + 6) = 2 ^ (n + 1) * 64 := by rw [Nat.pow_add]
  obtain ⟨u', v', s, hg, hs, -⟩ := phase_ge hdr0 (Or.inl rfl) (R ++ rf (n + 1 + 6 - R.length) false)
    (false :: false :: rf (n + 2) true) blank (cons true blank) (2 ^ (n + 1)) (by omega) (by
      rw [val_pad, List.length_append, List.length_replicate, show R.length + (n + 1 + 6 - R.length) = n + 1 + 6 by omega, e7]; omega)
  have e : tcfg hdr0 (R ++ rf (n + 1 + 6 - R.length) false) (false :: false :: rf (n + 2) true) blank (cons true blank)
      = tcfg hdr0 R (false :: false :: rf (n + 2) true) blank (cons true blank) := by simp only [tcfg, encU_pad]
  rw [e] at hs
  exact ⟨s, hg, _, hs⟩

end H163594
