import Long

/-! # The mirror twin: no halt in the first 10^30 steps

1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB has the table of 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC with left and right exchanged
and the states renamed, and starts in the state that is E there.  So the same program answers for it, started from another wall.
`native_decide` with compiled code loaded (`check_long.sh`), about 20 minutes. -/

namespace H36703

open TM

/-- The table of 1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB. -/
def twin : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .F)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .R, .D)
  | .C, false => some (true, .L, .A)
  | .C, true => some (false, .L, .D)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .R, .A)
  | .E, false => some (false, .L, .B)
  | .E, true => none
  | .F, false => some (false, .L, .B)
  | .F, true => some (true, .R, .B)

/-- The states of `trans`, as those of the twin. -/
def toTwin : St → St
  | .A => .D | .B => .E | .C => .B | .D => .C | .E => .A | .F => .F

theorem twin_table : ∀ q b, twin (toTwin q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, toTwin t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

theorem twin_steps (n : Nat) (c : Config) : TM.steps twin n (mirrorCfg toTwin c) = (steps n c).map (mirrorCfg toTwin) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [TM.steps, step_mirrorCfg trans twin toTwin twin_table]
    cases TM.step trans c with
    | none => rfl
    | some d => exact ih d

/-- The run of `trans` from state E, by the program. -/
theorem runs_long_E : ∃ d, steps (10 ^ 30) (blankCfg .E) = some d :=
  long_run (n := 246875) (c := 0) (w := wallE) (f := 10 ^ 8) (m := 10000) (k := 10 ^ 6)
    (by native_decide) (by native_decide) (by native_decide)

/-- **1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB does not halt in its first 10^30 steps from blank tape.** -/
theorem twin_runs_long : ∃ d, TM.steps twin (10 ^ 30) (blankCfg .A) = some d := by
  obtain ⟨d, h⟩ := runs_long_E
  exact ⟨mirrorCfg toTwin d, by rw [show blankCfg St.A = mirrorCfg toTwin (blankCfg .E) from (mirrorCfg_blank toTwin .E).symm, twin_steps, h]; rfl⟩

end H36703

#print axioms H36703.twin_runs_long
