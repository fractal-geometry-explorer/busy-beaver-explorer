import Machine
import Machine168016
import TM.Insert

/-!
# 1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_---1RA is 168016's table started in state F

Mirror the tape and rename the states A→F, B→C, C→D, D→A, E→B, F→E: the table of this machine becomes exactly the
table of `1RB1RA_1RC1LB_0LD0RA_1RF1LE_---1LF_1LC0LF` (bbchallenge 168016; `Machine168016.lean` is a copy of its
generated `Machine.lean`). So every run of this machine is a run of that one, step for step, and in particular this
machine halts from blank tape exactly when 168016's table halts from blank tape started in state F.
Everything proved about 168016's table (its counter moves `M`, `Z` with their exact step counts in its
`lean/Counter.lean`) holds here through `toH`.
-/

namespace H48098

open TM

/-- The state renaming. -/
def ren : St → H168016.St
  | .A => .F
  | .B => .C
  | .C => .D
  | .D => .A
  | .E => .B
  | .F => .E

/-- A configuration of this machine as one of 168016's table: mirrored, states renamed. -/
def toH (c : Config) : Cfg H168016.St := mirrorCfg ren c

theorem trans_ren (q : St) (b : Bool) :
    H168016.trans (ren q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, ren t.2.2)) := by
  cases q <;> cases b <;> rfl

/-- One step here is one step of 168016's table on the mirrored, renamed configuration. -/
theorem step_toH (c : Config) : TM.step H168016.trans (toH c) = (step c).map toH :=
  step_mirrorCfg trans H168016.trans ren trans_ren c

/-- **Same table.** This machine halts from blank tape iff 168016's table halts from blank tape in state F. -/
theorem halts_iff_168016_F : HaltsFromBlank ↔ TM.Halts H168016.trans (TM.blankCfg H168016.St.F) := by
  refine (halts_of_map trans H168016.trans toH step_toH init).trans ?_
  show TM.Halts H168016.trans (mirrorCfg ren (TM.blankCfg St.A)) ↔ _
  rw [mirrorCfg_blank]
  rfl

end H48098
