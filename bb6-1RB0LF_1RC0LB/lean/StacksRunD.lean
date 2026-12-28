import StacksDataD
import TM.Insert

/-!
# The same long run for 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF

`1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF` has the table of `Machine.lean` with the states renamed, started in the
state called D here.  Its run is therefore the run of the two-stack form from another start (`sD`).
-/

namespace BB6e.FromD

open TM

/-- The transition table of 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF. -/
def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .D)
  | .B, false => some (true, .L, .C)
  | .B, true => none
  | .C, false => some (true, .R, .F)
  | .C, true => some (false, .L, .D)
  | .D, false => some (false, .R, .E)
  | .D, true => some (true, .L, .C)
  | .E, false => some (true, .R, .A)
  | .E, true => some (true, .R, .F)
  | .F, false => some (true, .R, .E)
  | .F, true => some (false, .L, .F)

/-- The new names of the states of `BB6e.trans`. -/
def f : St → St
  | .A => .C
  | .B => .F
  | .C => .E
  | .D => .A
  | .E => .B
  | .F => .D

theorem same_table : ∀ q b, trans (f q) b = (BB6e.trans q b).map (fun t => (t.1, t.2.1, f t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

theorem steps_f : ∀ (n : Nat) (c : Config), TM.steps trans n (renameCfg f c) = (BB6e.steps n c).map (renameCfg f) := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    simp only [TM.steps, step_renameCfg BB6e.trans trans f same_table c]
    cases TM.step BB6e.trans c with
    | none => rfl
    | some c' => exact ih c'

theorem wayD_ok : (pieces wayDRounds sD wayD).all Task.get = true := by native_decide

theorem wayD_end : 10000000000000 ≤ (wayD.getLastD sD).c := by native_decide

/-- `1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF` does not halt in its first 10¹³ steps from blank tape. -/
theorem blank_runs_1e13 : ∃ n c, 10000000000000 ≤ n ∧ TM.steps trans n (blankCfg .A) = some c := by
  obtain ⟨n, c, hn, h⟩ := no_halt_of_piecesD wayD_ok
  refine ⟨n, renameCfg f c, Nat.le_trans wayD_end hn, ?_⟩
  have h₁ := steps_f n (blankCfg .D)
  rw [h] at h₁
  exact h₁

#print axioms blank_runs_1e13

end BB6e.FromD
