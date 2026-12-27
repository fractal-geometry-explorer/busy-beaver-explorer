import Machine

/-! # A level from which 1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB halts

The run from blank tape is a sequence of levels.  A level starts with the head in state D on the first cell of
`0011111 100 (10111)^b T`, with blanks around it, where `T` is a short tail.  From the level `b = 60`,
`T = 1001111011110 (111100)^17 1111000111` the machine halts.  So no property shared by all levels excludes a halt; this
says nothing about the run from blank tape, which is not known to reach such a tail.  Found with `c/levels.cpp`.

The two machines with the same table, 1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE and
1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC, halt from the same tape in their matching states. -/

namespace H180438

open TM

/-- `n` copies of a word. -/
def copies (n : Nat) (w : List Bool) : List Bool := (List.replicate n w).flatten

/-- `0011111 100 (10111)^60 1001111011110 (111100)^17 1111000111`. -/
def haltTape : List Bool :=
  [false, false, true, true, true, true, true, true, false, false] ++
  copies 60 [true, false, true, true, true] ++
  [true, false, false, true, true, true, true, false, true, true, true, true, false] ++
  copies 17 [true, true, true, true, false, false] ++
  [true, true, true, true, false, false, false, true, true, true]

/-- From that tape, head in state D on its first cell, the machine halts after exactly 447,797 steps.
Evaluated by compiled code on the list simulator (`native_decide`). -/
theorem haltTape_halts :
    ∃ c, steps 447797 (⟨[], haltTape, .D⟩ : FCfg St).toCfg = some c ∧ step c = none := by
  have h : (match fsteps 447797 ⟨[], haltTape, .D⟩ with
      | some c => (fstep c).isNone
      | none => false) = true := by native_decide
  cases e : fsteps 447797 ⟨[], haltTape, .D⟩ with
  | none => rw [e] at h; cases h
  | some c =>
    rw [e] at h
    refine ⟨c.toCfg, ?_, ?_⟩
    · show TM.steps trans 447797 _ = _
      rw [FCfg.steps_eq]
      show (fsteps 447797 ⟨[], haltTape, .D⟩).map FCfg.toCfg = _
      rw [e]; rfl
    · show TM.step trans _ = _
      rw [FCfg.step_eq]
      cases e2 : TM.fstep trans c with
      | none => rfl
      | some c' => simp [fstep, e2] at h

end H180438
