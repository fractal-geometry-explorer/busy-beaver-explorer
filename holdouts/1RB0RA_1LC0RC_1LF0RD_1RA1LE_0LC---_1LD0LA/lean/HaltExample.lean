import Machine

/-! # A tape of the machine's normal form from which 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA halts

The tapes of the run from blank tape are blocks of `011` between the separators `1`, `01`, `111`, with the head in
state D on the leftmost cell at the start of each sweep.  The tape below has that form
(`2 01 5 1 3 111 6 1 3 1 1 01 6 1 2 1 2`: block lengths and separators) and the machine halts from it after 18,701
steps (in its 41st sweep).  So no property shared by all tapes of this form excludes a halt; this says nothing about the
run from blank tape, which does not pass through this tape.  Found by `py/walls.py random 22 20000 400`. -/

namespace H26127

open TM

/-- `(011)^2 01 (011)^5 1 (011)^3 111 (011)^6 1 (011)^3 1 (011) 01 (011)^6 1 (011)^2 1 (011)^2`. -/
def haltTape : List Bool :=
  [false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true,
   false, true, true, false, true, true, true, false, true, true, false, true, true, false, true, true, true,
   true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true,
   false, true, true, true, false, true, true, false, true, true, false, true, true, true, false, true, true,
   false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true,
   false, true, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true]

/-- From that tape, head in state D on its first cell, the machine halts after exactly 18,701 steps.
Evaluated by Lean's kernel on the list simulator. -/
theorem haltTape_halts :
    ∃ c, steps 18701 (⟨[], haltTape, .D⟩ : FCfg St).toCfg = some c ∧ step c = none := by
  have h : (match fsteps 18701 ⟨[], haltTape, .D⟩ with
      | some c => (fstep c).isNone
      | none => false) = true := by decide +kernel
  cases e : fsteps 18701 ⟨[], haltTape, .D⟩ with
  | none => rw [e] at h; cases h
  | some c =>
    rw [e] at h
    refine ⟨c.toCfg, ?_, ?_⟩
    · show TM.steps trans 18701 _ = _
      rw [FCfg.steps_eq]
      show (fsteps 18701 ⟨[], haltTape, .D⟩).map FCfg.toCfg = _
      rw [e]; rfl
    · show TM.step trans _ = _
      rw [FCfg.step_eq]
      cases e2 : TM.fstep trans c with
      | none => rfl
      | some c' => simp [fstep, e2] at h

end H26127
