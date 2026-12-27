import Orbit

/-!
# How long one rebuild takes: 1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB

`rebuild_complete` (`WalkComplete.lean`) says that the machine gets from one V = 0 moment to the next, not how long it
takes.  The last part of a rebuild is a countdown of V from 2^(n + 5 i + 3) − δ to 0, every tick is at least one step,
and δ < 2^(7 i + 3) (`walk_delta_lt`).  So from every V = 0 moment with n digits where the map is defined the machine
runs for at least 2^n steps (`rebuild_lasts`).
-/

set_option linter.unusedVariables false

namespace H49767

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
  | cons b v => cases b <;> simp [dec, encV, dV, cons] at e2

theorem tick_ge (H : List Bool) (hH : H = hdr0 ∨ H = hdr1) (u v : List Bool) (hu : false ∈ u) (hv : true ∈ v) (L R : Tape) :
    ∃ s, 1 ≤ s ∧ steps s (tcfg H u v L R) = some (tcfg H (inc u) (dec v) L R) := by
  obtain ⟨s, hs⟩ := tick H hH u v hu hv L R
  cases s with
  | zero => simp only [steps, TM.steps, Option.some.injEq] at hs; exact absurd hs (tick_ne H u v _ hv L R)
  | succ s => exact ⟨s + 1, by omega, hs⟩

theorem ticks_ge (H : List Bool) (hH : H = hdr0 ∨ H = hdr1) (L R : Tape) :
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
theorem phase_ge (H : List Bool) (hH : H = hdr0 ∨ H = hdr1) (u v : List Bool) (L R : Tape) (k : Nat)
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

/-- **A rebuild from n digits of V lasts at least 2^n steps.** -/
theorem rebuild_lasts (h : Bool) (N : List Bool) (n : Nat) (hn : 1 ≤ n) (i : Nat) (b : Bool) (δ : Nat)
    (hw : H49767Delta.walk h (pairsOf N) = some (i, b, δ)) (hL : N.length ≤ n + 1) (hi : 2 * i + 2 ≤ N.length) :
    Lasts (2 ^ n) (mcfg h N n) := by
  have H := RB_complete h N n hn i b δ hw hL hi
  obtain ⟨⟨h', X', lv', vv'⟩, hR⟩ := Option.ne_none_iff_exists'.mp H
  obtain ⟨i1, δ1, pre, hw1, hN, hpre, hlv, hvv⟩ := RB_closed _ h N n hn h' X' lv' vv' hR
  rw [hw] at hw1
  simp only [Option.some.injEq, Prod.mk.injEq] at hw1
  obtain ⟨rfl, rfl, rfl⟩ := hw1
  have hδ := H49767Delta.walk_delta_lt h (pairsOf N) i b δ hw
  have e1 : 2 ^ (7 * i + 3) ≤ 2 ^ (n + 5 * i + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have e2 : 2 ^ n ≤ 2 ^ (n + 5 * i + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have e3 : 2 ^ lv' = 2 * 2 ^ (n + 5 * i + 2) := by rw [hlv, Nat.pow_succ]; omega
  unfold RB at hR
  split at hR
  · rename_i o ho
    obtain ⟨v, hl, hv, hR1⟩ := startW_ok h N n hn o ho
    obtain ⟨z, hzl, hzv, hR2⟩ := W_ok _ _ _ _ _ _ b X' lv' vv' hR v hl hv blank (cons true blank)
    refine Lasts.after (hR1.trans hR2) ?_
    have e : ccfg [] b X' blank z (cons true blank) =
        tcfg (hdr b) (X' ++ rf (lv' + 1) false) z blank (cons true blank) := by
      simp only [ccfg, tcfg, app, encU_append, encU_zeros_blank]
    rw [e]
    have hX := val_lt X'
    have hz := val_lt z
    have hp := Nat.two_pow_pos lv'
    have hq := Nat.two_pow_pos X'.length
    obtain ⟨u', v', s, hg, hs, -⟩ := phase_ge (hdr b) (hdr_or b) (X' ++ rf (lv' + 1) false) z blank (cons true blank)
      (2 ^ n) (by omega) (by
        simp only [val_append, val_replicate_false, List.length_append, List.length_replicate, Nat.mul_zero, Nat.add_zero]
        rw [Nat.pow_add, Nat.pow_succ]
        have h1 : 2 ^ X'.length * 1 ≤ 2 ^ X'.length * 2 ^ lv' := Nat.mul_le_mul_left _ hp
        have h2 : 1 * 2 ^ lv' ≤ 2 ^ X'.length * 2 ^ lv' := Nat.mul_le_mul_right _ hq
        rw [← Nat.mul_assoc]; omega)
    exact ⟨s, hg, _, hs⟩
  · cases hR

end H49767
