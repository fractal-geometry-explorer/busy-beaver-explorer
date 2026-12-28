import Levels
import TM.SameTable

/-!
# The other two holdouts with this table

`1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` is the mirror image of the table of `Machine.lean` started in state `C`;
`1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` is the table itself started in state `D`.
-/

namespace H180438

open TM

/-- The table of 1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE. -/
def transM : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .A)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .R, .B)
  | .C, false => some (true, .L, .E)
  | .C, true => some (false, .L, .D)
  | .D, false => some (false, .L, .B)
  | .D, true => some (true, .L, .D)
  | .E, false => some (false, .R, .A)
  | .E, true => some (false, .L, .F)
  | .F, false => none
  | .F, true => some (false, .R, .E)

/-- The table of 1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC. -/
def transS : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .A)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .R, .E)
  | .C, false => some (false, .L, .D)
  | .C, true => some (false, .R, .F)
  | .D, false => some (true, .L, .A)
  | .D, true => some (true, .L, .D)
  | .E, false => some (false, .R, .A)
  | .E, true => some (true, .R, .E)
  | .F, false => none
  | .F, true => some (false, .L, .C)

/-- The names of the states in the mirror machine. -/
def nameM : St → St
  | .C => .A | .D => .B | .A => .C | .E => .D | .B => .E | .F => .F

/-- The names of the states in the other one. -/
def nameS : St → St
  | .D => .A | .A => .B | .B => .C | .C => .D | .E => .E | .F => .F

/-- A table that moves in step with this one makes as many steps. -/
theorem steps_map {δ : St → Bool → Option (Bool × Dir × St)} (f : Config → TM.Cfg St)
    (h : ∀ c, TM.step δ (f c) = (step c).map f) (n : Nat) (c : Config) : TM.steps δ n (f c) = (steps n c).map f := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have e := h c
    cases d : TM.step trans c with
    | none => rw [show step c = none from d] at e; simp only [TM.steps, e, d]; rfl
    | some d' => rw [show step c = some d' from d] at e; simp only [TM.steps, e, d]; exact ih d'

theorem mirror_long {N : Nat} (h : long .C N = true) : ∃ c, TM.steps transM N (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := long_sound h
  have := steps_map (mirrorCfg nameM) (step_mirrorCfg trans transM nameM (by intro q b; cases q <;> cases b <;> rfl)) N (blankCfg .C)
  rw [mirrorCfg_blank, hc] at this
  exact ⟨_, this⟩

theorem partner_long {N : Nat} (h : long .D N = true) : ∃ c, TM.steps transS N (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := long_sound h
  have := steps_map (renameCfg nameS) (step_renameCfg trans transS nameS (by intro q b; cases q <;> cases b <;> rfl)) N (blankCfg .D)
  rw [hc] at this
  exact ⟨_, this⟩

end H180438
