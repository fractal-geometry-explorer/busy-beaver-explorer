import Machine
import Sweep
import Cycle
import CycleTwins

/-! # A tape of the cycle's kind that halts

The configurations at the start of the cycle of `Cycle.lean` have first block `1^9`, an empty list, tail 1, a gap and
regular frames.  This form does not protect from a halt: `form_can_halt` gives such a configuration, with gap 1 instead
of the 6 of the cycle and six short frames, that halts after 231 116 steps whatever stands further right.

The same run shows that falling back into the cycle is not enough either.  At its last 567 steps to a new leftmost cell
at least 200 cells at the left end are those of the cycle; the halt comes on the long trip to the right after them, at an isolated
`1` that the earlier part of the run had left there (checked by `py/endcycle.py halt`, not in Lean).

Kernel only.
-/

namespace H103931

open TM

def haltWord : List (Nat × Nat) := [(0, 1), (1, 0), (0, 1), (0, 0), (1, 0), (0, 1)]

/-- The head is on a blank cell in state F. -/
def atHalt : Option (List Bool × List Bool × St) → Bool
  | some (_, false :: _, .F) => true
  | _ => false

theorem halt_window : atHalt (wrun 231116 (ones 4 ++ encRL []) (zers 5 ++ framesL haltWord) .D) = true := by
  decide +kernel

/-- **A tape of the cycle's form that halts**, for every tape `X` further right. -/
theorem form_can_halt (X : Tape) : Halts trans (SCfg.cfg ⟨[], 1, 1, haltWord⟩ X) := by
  have key : ∀ o, wrun 231116 (ones 4 ++ encRL []) (zers 5 ++ framesL haltWord) .D = o → atHalt o = true →
      Halts trans (SCfg.cfg ⟨[], 1, 1, haltWord⟩ X) := by
    intro o ho ha
    match o, ha with
    | some (l, false :: r, .F), _ =>
      have h := wrun_ok _ ho X
      rw [← app_app, ← app_app, app_ones, app_zers, app_framesL, app_encRL] at h
      exact ⟨_, _, h, rfl⟩
  exact key _ rfl halt_window

theorem form_can_halt_B (X : Tape) : Halts transB (renameCfg toB (SCfg.cfg ⟨[], 1, 1, haltWord⟩ X)) := by
  obtain ⟨n, c, h, e⟩ := form_can_halt X
  exact ⟨n, _, steps_map stepB n h, by rw [stepB, show step c = none from e]; rfl⟩

theorem form_can_halt_C (X : Tape) : Halts transC (mirrorCfg toC (SCfg.cfg ⟨[], 1, 1, haltWord⟩ X)) := by
  obtain ⟨n, c, h, e⟩ := form_can_halt X
  exact ⟨n, _, steps_map stepC n h, by rw [stepC, show step c = none from e]; rfl⟩

#print axioms form_can_halt
#print axioms form_can_halt_B
#print axioms form_can_halt_C

end H103931
