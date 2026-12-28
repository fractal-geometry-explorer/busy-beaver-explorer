import Jump
import TM.SameTable

/-!
# The holdout 1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF

Its table is the one of `Machine.lean` with left and right exchanged and other names for the states, so its run from blank tape is the mirror image of that
table's run started in state `E`.
-/

namespace H3389

open TM

/-- The table of 1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF. -/
def transM : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .B)
  | .B, false => some (true, .R, .C)
  | .B, true => some (true, .L, .D)
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .R, .D)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .R, .C)
  | .E, false => some (true, .L, .F)
  | .E, true => none
  | .F, false => some (false, .L, .A)
  | .F, true => some (true, .R, .F)

/-- The names of the states. -/
def name : St → St
  | .A => .C | .B => .D | .C => .E | .D => .F | .E => .A | .F => .B

theorem mirror_steps (n : Nat) (c : Config) : TM.steps transM n (mirrorCfg name c) = (steps n c).map (mirrorCfg name) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h := step_mirrorCfg trans transM name (by intro q b; cases q <;> cases b <;> rfl) c
    simp only [TM.steps, h]
    cases TM.step trans c with
    | none => rfl
    | some d => exact ih d

/-- `N` steps of the table from blank tape in state `E` are `N` steps of the other machine from blank tape. -/
theorem mirror_long {N : Nat} (h : long .E N = true) : ∃ c, TM.steps transM N (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := long_sound h
  have := mirror_steps N (blankCfg .E)
  rw [mirrorCfg_blank, hc] at this
  exact ⟨_, this⟩

end H3389
