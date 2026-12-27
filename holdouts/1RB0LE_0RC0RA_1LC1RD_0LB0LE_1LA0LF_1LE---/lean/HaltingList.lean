import Machine

/-!
# 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---: a tape of the same shape as the machine's own that halts

The machine's own tape is a list of stretches `0 (10)^n` one after the other (two of them meet in `00`).  The list
`1, 3, 8, 32, 39, 12` on blank tape, with the head on its first cell in state E, halts after 23,062 steps. So the shape alone
does not keep the machine from halting; a proof must use the lengths.
-/

namespace H59397

open TM

/-- `0 (10)^n` for each `n` of the list, one after the other. -/
def cells : List Nat → List Bool
  | [] => []
  | n :: ns => (false :: (List.replicate n [true, false]).flatten) ++ cells ns

/-- The tape of a list, head on its first cell in state E. -/
def ofList (ns : List Nat) : FCfg St := ⟨[], cells ns, .E⟩

/-- This list halts: 23,062 steps are made and there is no next one. -/
theorem list_halts :
    (∃ c, steps 23062 (ofList [1, 3, 8, 32, 39, 12]).toCfg = some c) ∧
      steps 23063 (ofList [1, 3, 8, 32, 39, 12]).toCfg = none := by
  constructor
  · have h : (TM.fsteps trans 23062 (ofList [1, 3, 8, 32, 39, 12])).isSome := by decide +kernel
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    exact ⟨c.toCfg, by show TM.steps trans _ _ = _; rw [FCfg.steps_eq, hc]; rfl⟩
  · have h : TM.fsteps trans 23063 (ofList [1, 3, 8, 32, 39, 12]) = none := by decide +kernel
    show TM.steps trans _ _ = _; rw [FCfg.steps_eq, h]; rfl

#print axioms list_halts

end H59397
