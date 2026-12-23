import TM.RLE

/-!
# The run-length simulator stops exactly when the machine halts

`TM/RLE.lean` proves that the run-length simulator is sound: a run that reaches a halt proves a halt (`runH_spec`),
and a run that accounts for `N` steps proves `N` steps without a halt (`run_ok`).  This file adds the converse, so
that for **every table**, every list of words `ws` and every sound jump rule

    the machine halts from `c`   if and only if   the simulator, started on `c`, stops.

No hypothesis on the run.  The statement is the same kind as the halts-iff of a machine's own macro engine (for
example `holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/Engine.lean`); what a machine folder adds to it is
the jump rule, and the theorem is only as informative as that rule is strong.

The converse needs every move to make at least one step.  A crossing or a jump could in principle account for zero
steps, so `moveP` takes such a move as one ordinary step instead.
-/

namespace TM

section
variable {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q))

/-- `move`, except that a move that accounts for no step is replaced by one ordinary step. -/
def moveP (ws : List (List Bool)) (jump : RCfg Q → Option (RCfg Q × Nat)) (c : RCfg Q) : Option (RCfg Q × Nat) :=
  match move δ ws jump c with
  | some (c', n + 1) => some (c', n + 1)
  | _ =>
    match rstep δ ws c with
    | some c' => some (c', 1)
    | none => none

theorem moveP_some (ws : List (List Bool)) {jump : RCfg Q → Option (RCfg Q × Nat)} (hj : JumpOK δ jump)
    {c c' : RCfg Q} {n : Nat} (h : moveP δ ws jump c = some (c', n)) :
    ∃ k, steps δ (k + 1) c.toCfg = some c'.toCfg := by
  unfold moveP at h
  split at h
  · next d m e =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k, hk, hs⟩ := move_some δ ws hj e
    exact ⟨k - 1, by rw [show k - 1 + 1 = k by omega]; exact hs⟩
  · cases e : rstep δ ws c with
    | none => rw [e] at h; cases h
    | some d =>
      rw [e] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := rstep_spec δ ws c
      rw [e] at this
      exact ⟨0, by simp [steps, this]⟩

theorem moveP_none (ws : List (List Bool)) {jump : RCfg Q → Option (RCfg Q × Nat)} {c : RCfg Q}
    (h : moveP δ ws jump c = none) : step δ c.toCfg = none := by
  unfold moveP at h
  split at h
  · cases h
  · cases e : rstep δ ws c with
    | none => rw [rstep_spec δ ws c, e]; rfl
    | some d => rw [e] at h; cases h

/-- Run with `moveP` until a halt (`true`) or the end of the fuel (`false`). -/
def runP (ws : List (List Bool)) (jump : RCfg Q → Option (RCfg Q × Nat)) : Nat → RCfg Q → Bool
  | 0, _ => false
  | fuel + 1, c =>
    match moveP δ ws jump c with
    | none => true
    | some (c', _) => runP ws jump fuel c'

theorem runP_halts (ws : List (List Bool)) {jump : RCfg Q → Option (RCfg Q × Nat)} (hj : JumpOK δ jump) :
    ∀ (fuel : Nat) (c : RCfg Q), runP δ ws jump fuel c = true → Halts δ c.toCfg
  | 0, c, h => by simp [runP] at h
  | fuel + 1, c, h => by
    simp only [runP] at h
    cases e : moveP δ ws jump c with
    | none => exact ⟨0, c.toCfg, rfl, moveP_none δ ws e⟩
    | some p =>
      obtain ⟨c', n⟩ := p
      rw [e] at h
      obtain ⟨m, d, h1, h2⟩ := runP_halts ws hj fuel c' h
      obtain ⟨k, hk⟩ := moveP_some δ ws hj e
      exact ⟨k + 1 + m, d, steps_seq δ hk h1, h2⟩

omit [DecidableEq Q] in
/-- A run of `a` steps is the start of the run to the halt. -/
theorem steps_split {a T : Nat} {c d c' : Cfg Q} (h : steps δ a c = some d) (hT : steps δ T c = some c')
    (hh : step δ c' = none) : a ≤ T ∧ steps δ (T - a) d = some c' := by
  induction a generalizing c T with
  | zero =>
    simp only [steps_zero, Option.some.injEq] at h
    subst h
    exact ⟨Nat.zero_le _, hT⟩
  | succ a ih =>
    cases T with
    | zero =>
      simp only [steps_zero, Option.some.injEq] at hT
      subst hT
      simp [steps, hh] at h
    | succ T =>
      cases hs : step δ c with
      | none => simp [steps, hs] at h
      | some e =>
        rw [steps_succ_of_step δ a hs] at h
        rw [steps_succ_of_step δ T hs] at hT
        obtain ⟨h1, h2⟩ := ih h hT
        exact ⟨by omega, by rw [show T + 1 - (a + 1) = T - a by omega]; exact h2⟩

theorem halts_runP (ws : List (List Bool)) {jump : RCfg Q → Option (RCfg Q × Nat)} (hj : JumpOK δ jump) :
    ∀ (T : Nat) (c : RCfg Q) (c' : Cfg Q), steps δ T c.toCfg = some c' → step δ c' = none →
    ∃ k, runP δ ws jump k c = true := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro c c' hT hh
    cases e : moveP δ ws jump c with
    | none => exact ⟨1, by simp [runP, e]⟩
    | some p =>
      obtain ⟨d, n⟩ := p
      obtain ⟨t, ht⟩ := moveP_some δ ws hj e
      obtain ⟨h1, h2⟩ := steps_split δ ht hT hh
      obtain ⟨k, hk⟩ := ih (T - (t + 1)) (by omega) d c' h2 hh
      exact ⟨k + 1, by simp [runP, e, hk]⟩

/-- **For every table: the machine halts from `c` if and only if the run-length simulator stops.** -/
theorem halts_iff_runP (ws : List (List Bool)) {jump : RCfg Q → Option (RCfg Q × Nat)} (hj : JumpOK δ jump)
    (c : RCfg Q) : Halts δ c.toCfg ↔ ∃ k, runP δ ws jump k c = true := by
  constructor
  · rintro ⟨T, c', hT, hh⟩
    exact halts_runP δ ws hj T c c' hT hh
  · rintro ⟨k, hk⟩
    exact runP_halts δ ws hj k c hk

omit [DecidableEq Q] in
/-- The simulator with no jump rule: crossings and steps only. -/
theorem jumpOK_none : JumpOK δ (fun _ => none) := by
  intro c c' n h; cases h

end

end TM

#print axioms TM.halts_iff_runP
