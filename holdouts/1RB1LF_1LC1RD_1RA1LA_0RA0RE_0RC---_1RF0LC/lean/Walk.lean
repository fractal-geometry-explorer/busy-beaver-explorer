import ModelFar
import TM.RadixWalk

/-!
# 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC and its two siblings: many steps of the integer model at once

A step of the model (`mstepN`) takes the block of `N` copies to `3N/2` and a constant, and rewrites the wall.  The new wall and the constant depend on the parity of `N` and on the
wall, not on the size of `N` (`mstep`).  So the last binary digits of `N` decide many steps, whatever the other digits are (`TM/RadixWalk.lean`).

* `model_rule`: a step as a rule of a walk whose states are the walls;
* `walk_ok`: a bound on the steps of the machine from a run of the walk.
-/

set_option autoImplicit false

namespace H3292

open TM

/-- The next wall for `N = 2 q + r`, and what is added to `3 q`.  The wall must be good, and the constant at least `-10^6`. -/
def wnext (ws : List It) (r : Nat) : Option (List It × Int) :=
  match mstep ws (r % 2 == 1) with
  | none => none
  | some (ws', om, _) => if okO ws' && decide (-1000000 ≤ om) then some (ws', om + 5 + r) else none

/-- The model in base 2. -/
def wlk (gap : Nat) : RadixWalk.Walk (List It) where
  p := 2
  lp := 1
  gap := gap
  digs _ := 1
  mul _ := 3
  nxt := wnext
  need _ := 1000000
  low := 2 ^ 40

/-- The machine comes from blank tape in state `q` to the wall `ws` with a block of `N` copies. -/
def Comes (q : St) (ws : List It) (N : Nat) : Prop := good ws = true ∧ ∃ t, steps t (blankCfg q) = some (S (wl ws) N)

theorem model_rule (st : St) (gap : Nat) : RadixWalk.Rule (wlk gap) (Comes st) := by
  rintro ws q r ws' a hr hneed hn ⟨hg, t, ht⟩
  simp only [wlk, Nat.pow_one] at hr hneed hn ht ⊢
  unfold wnext at hn
  split at hn
  · cases hn
  next V om orr e =>
  split at hn
  case isFalse => cases hn
  next hc =>
  cases hn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨ho, hom⟩ := hc
  have hb : ((2 * q + r) % 2 == 1) = (r % 2 == 1) := by congr 1; omega
  have h1 : mstepN ws (2 * q + r) = some (ws', (3 * q + 5 + r + om).toNat) := by
    unfold mstepN
    rw [hb, e]
    simp only
    have : ((if (2 * q + r) % 2 = 0 then 3 * (2 * q + r) / 2 + 5 else (3 * (2 * q + r) + 9) / 2 : Nat) : Int) = 3 * q + 5 + r := by
      split <;> omega
    rw [this, ite_f (by omega)]
  have hs := step_ok1 ws ws' _ _ (stepRes_complete ws ws' _ _ hg (by omega) (by omega) h1)
  obtain ⟨m, -, hm⟩ := hs
  exact ⟨_, ⟨mstep_good ws _ ws' om orr hg e ho, t + m, steps_seq H3292.trans ht hm⟩, by omega⟩

/-- `K` steps of the model from `(ws, N)`, one by one, with all checks. -/
def ahead : Nat → List It → Nat → Option (List It × Nat)
  | 0, ws, N => some (ws, N)
  | K + 1, ws, N => match mstepN ws N with
    | none => none
    | some (ws', M) => if okO ws' && decide (5 ≤ N ∧ 1 ≤ M) then ahead K ws' M else none

theorem ahead_ok {st : St} : ∀ (K : Nat) {ws ws' : List It} {N N' : Nat}, ahead K ws N = some (ws', N') → Comes st ws N → Comes st ws' N'
  | 0, _, _, _, _, h, hc => by cases h; exact hc
  | K + 1, ws, ws', N, N', h, ⟨hg, t, ht⟩ => by
    unfold ahead at h
    split at h
    · cases h
    next V M e =>
    split at h
    case isFalse => cases h
    next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨ho, h5, hM⟩ := hc
    obtain ⟨om, orr, hm, -⟩ := mstepN_spec ws V N M e
    obtain ⟨m, -, hs⟩ := step_ok1 ws V N M (stepRes_complete ws V N M hg h5 hM e)
    exact ahead_ok K h ⟨mstep_good ws _ V om orr hg hm ho, t + m, steps_seq H3292.trans ht hs⟩

/-- `K` steps one by one, then at most `f` jumps until `N` has at least `B` binary digits. -/
def wfar (K gap f B E : Nat) (ws : List It) (N : Nat) : Bool :=
  match ahead K ws N with
  | none => false
  | some (ws, N) => match RadixWalk.run (wlk gap) B f ws N with
    | none => false
    | some (_, n) => decide (10 ^ E ≤ n) && decide (1 ≤ n)

/-- **Bounded run**, from the start state `q`. -/
theorem walk_ok {K gap f B E n N : Nat} {q : St} {ws : List It} (h0 : steps n (blankCfg q) = some (S (wl ws) N)) (hg : good ws = true)
    (h : wfar K gap f B E ws N = true) : ∀ t, t ≤ 10 ^ E → ∃ c, steps t (blankCfg q) = some c := by
  unfold wfar at h
  split at h
  · cases h
  next ws₁ N₁ e₁ =>
  split at h
  · cases h
  next ws₂ N₂ e₂ =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, m, hm⟩, -⟩ := RadixWalk.run_sound (W := wlk gap) (show 0 < 2 by decide) (fun _ => show 0 < 3 by decide) (model_rule q gap) B
    _ _ _ _ _ e₂ (ahead_ok K e₁ ⟨hg, n, h0⟩)
  generalize 10 ^ E = X at *
  refine TM.PowSieve.runs_to fun _ => ⟨m, _, ?_, hm⟩
  obtain ⟨k, rfl⟩ : ∃ k, N₂ = k + 1 := ⟨N₂ - 1, by omega⟩
  have := TM.PowSieve.time_ge hm (i := 3 * k + 1) (Or.inr (block_at (cons true blank) k))
  omega

theorem main_walk {K gap f B E : Nat} (h : wfar K gap f B E [.o 2] 48 = true) : ∀ t, t ≤ 10 ^ E → ∃ c, steps t init = some c :=
  walk_ok (q := .A) (by rw [wl_start]; exact blank_to_start) rfl h

end H3292

theorem H22465.walk {K gap f B E : Nat} (h : H3292.wfar K gap f B E [] 51 = true) :
    ∀ t, t ≤ 10 ^ E → ∃ c, TM.steps H22465.trans t (TM.blankCfg .A) = some c := by
  intro t ht
  obtain ⟨c, hc⟩ := H3292.walk_ok (q := .B) H3292.fromB_to_start rfl h t ht
  refine H3292.runs_map (TM.mirrorCfg H22465.f) (TM.step_mirrorCfg H22465.trans H3292.trans H22465.f H22465.hδ) t _ c ?_
  rw [show TM.mirrorCfg H22465.f (TM.blankCfg .A) = TM.blankCfg (H22465.f .A) from TM.mirrorCfg_blank H22465.f .A]
  exact hc

theorem H126070.walk {K gap f B E : Nat} (h : H3292.wfar K gap f B E [] 52 = true) :
    ∀ t, t ≤ 10 ^ E → ∃ c, TM.steps H126070.trans t (TM.blankCfg .A) = some c := by
  intro t ht
  obtain ⟨c, hc⟩ := H3292.walk_ok (q := .C) H3292.fromC_to_start rfl h t ht
  exact H3292.runs_map (TM.renameCfg H126070.f) (TM.step_renameCfg H126070.trans H3292.trans H126070.f H126070.hδ) t
    (TM.blankCfg .A) c hc

#print axioms H126070.walk
