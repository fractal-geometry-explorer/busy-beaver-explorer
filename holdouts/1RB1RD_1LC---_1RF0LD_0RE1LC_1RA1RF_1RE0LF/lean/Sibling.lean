import Frame
import TM.Insert

/-!
# The token map decides 1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA too

`1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA` (bbchallenge id 108051) is this machine's table with the states renamed,
started in state C. One step from blank tape in state C is the token state `Fs 1 [] []` (F on blank, one 1 behind
it), so its halting question is the orbit of the same token map `next` (Frame.lean, unchanged) from another start.
-/

namespace H139327

open TM

/-- Started in state C, the table is at the token state `Fs 1 [] []` after one step. -/
theorem fromC_start : steps 1 (blankCfg .C) = some (MS.cfg ⟨.Fs 1, [], []⟩) := by
  show steps 1 ⟨blank, blank, .C⟩ = some ⟨rep 1 [true] (cons false blank), blank, .F⟩
  rw [cons_false_blank]
  rfl

/-- **Started in state C, the table halts iff the token map's orbit from `Fs 1 [] []` stops.** -/
theorem halts_iff_fromC : Halts trans (blankCfg .C) ↔ ∃ n, orbit next ⟨.Fs 1, [], []⟩ n = none :=
  halts_iff_orbit (Rel := fun s c => c = s.cfg) ⟨1, _, fromC_start, rfl⟩ (fun s _ h => h ▸ next_sound s)

end H139327

namespace H108051

open TM

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- The transition table of 1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA. -/
def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .F)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .L, .B)
  | .C, false => some (true, .R, .D)
  | .C, true => some (true, .R, .B)
  | .D, false => some (true, .R, .E)
  | .D, true => some (true, .R, .F)
  | .E, false => some (true, .L, .A)
  | .E, true => none
  | .F, false => some (false, .R, .C)
  | .F, true => some (true, .L, .A)

def text : String := "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA"

abbrev HaltsFromBlank : Prop := TM.Halts trans (TM.blankCfg .A)

/-- This machine's states as states of 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF. -/
def f : St → H139327.St
  | .A => .C
  | .B => .F
  | .C => .E
  | .D => .A
  | .E => .B
  | .F => .D

theorem hδ : ∀ q b, H139327.trans (f q) b = (trans q b).map (fun t => (t.1, t.2.1, f t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **halts_iff**: 1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA halts from blank tape iff the orbit of the token map of
1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF from `Fs 1 [] []` stops (by `next_none_iff`, exactly at F on a run of
three 0s or E on a run of two 0s). Kernel only. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n, TM.orbit H139327.next ⟨.Fs 1, [], []⟩ n = none :=
  (halts_of_map trans H139327.trans (renameCfg f) (step_renameCfg trans H139327.trans f hδ) (blankCfg .A)).trans
    H139327.halts_iff_fromC

end H108051
