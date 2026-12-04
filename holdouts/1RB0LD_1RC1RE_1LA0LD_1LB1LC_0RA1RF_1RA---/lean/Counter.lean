import Machine
import TwinMacro

/-!
# 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- runs the counter rule of 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---

The table of this machine is the table of 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD--- (`H16609`, restated in
`TwinMachine.lean`) read in a mirror, with the states A and D exchanged (`is_mirror`).  So every run of that machine
is, cell for cell in the mirror, a run of this one (`mirror_steps`), and its Lean counter rule (`ordinary_visit`, in
`TwinMacro.lean`, generated and composed in the twin's folder and copied here by `py/twin_lean.py`) holds here:

* `W k ps` is a *sweep start* of this machine: D on the leftmost cell, reading 0, then the counter list in the
  mirror, `0 0 (10)^k s₁ (10)^c₁ s₂ …` read from the head rightwards (`ps` the pairs (separator, counter) after
  the last counter `k`, nearest first);
* `ordinary_sweep`: whenever the twin's rule `ordinary k ps` gives `(k', ps')`, this machine goes from `W k ps` to
  `W k' ps'` (the carry passes the odd counters with a separator 0, a counter loses one, `k` gains 3; `none` for the
  rebuilds, which this covers no more than the twin's file does);
* `sweep161`: from blank tape this machine is at the sweep start `W 2 [(0, 6), (1, 3), (1, 1)]` after 161 steps,
  the fourth sweep start of its run, and the first of a stretch of ordinary sweeps (`py/via_twin.py check` compares
  the first 1,200 sweeps with the twin's visits).

Written by hand; kernel only.
-/

namespace TM

section
variable {Q₁ Q₂ : Type} {δ₁ : Q₁ → Bool → Option (Bool × Dir × Q₁)} {δ₂ : Q₂ → Bool → Option (Bool × Dir × Q₂)}
  {φ : Q₂ → Q₁} [DecidableEq Q₂]

theorem mirror_steps (hδ : ∀ q b, δ₁ (φ q) b = (δ₂ q b).map (fun t => (t.1, t.2.1.flip, φ t.2.2)))
    (n : Nat) (c : Cfg Q₂) : steps δ₁ n (mirrorCfg φ c) = (steps δ₂ n c).map (mirrorCfg φ) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [steps, step_mirrorCfg δ₂ δ₁ φ hδ c]
    cases step δ₂ c with
    | none => rfl
    | some c' => exact ih c'

end

end TM

namespace H37988

open TM

/-- The state of this machine that each state of the twin is. -/
def toSt : H16609.St → St
  | .A => .D
  | .B => .B
  | .C => .C
  | .D => .A
  | .E => .E
  | .F => .F

theorem is_mirror : ∀ q b, trans (toSt q) b = (H16609.trans q b).map (fun t => (t.1, t.2.1.flip, toSt t.2.2)) := by
  intro q b
  cases q <;> cases b <;> rfl

/-- A sweep start: D on the leftmost cell, reading 0; then the twin's visit tape `V k ps` in the mirror. -/
def W (k : Nat) (ps : List (Bool × Nat)) : Config := ⟨blank, cons false (H16609.u k (H16609.encLT ps blank)), .D⟩

theorem W_mirror (k : Nat) (ps : List (Bool × Nat)) : mirrorCfg toSt (H16609.V k ps) = W k ps := rfl

/-- **The counter rule of the twin, on this machine.** -/
theorem ordinary_sweep (k : Nat) (ps : List (Bool × Nat)) (r : Nat × List (Bool × Nat))
    (h : H16609.ordinary k ps = some r) : ∃ n, 1 ≤ n ∧ steps n (W k ps) = some (W r.1 r.2) := by
  obtain ⟨n, hn⟩ := H16609.ordinary_visit k ps r h
  have hm := mirror_steps is_mirror (n + 1) (H16609.V k ps)
  rw [show TM.steps H16609.trans (n + 1) (H16609.V k ps) = some (H16609.V r.1 r.2) from hn] at hm
  exact ⟨n + 1, by omega, hm⟩

/-- From blank tape, the sweep start `W 2 [(0, 6), (1, 3), (1, 1)]` after 161 steps. -/
theorem sweep161 : steps 161 init = some (W 2 [(false, 6), (true, 3), (true, 1)]) := by
  have h := blank_reaches trans (q := St.A) (n := 161)
    (c := ⟨[], [false, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true,
      false, true, true, false, true, false, true, false, true, true, false, true], .D⟩) (by decide +kernel)
  exact h

end H37988
