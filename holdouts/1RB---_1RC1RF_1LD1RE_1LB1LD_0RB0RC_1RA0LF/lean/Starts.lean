import PhaseMap
import TM.SameTable

/-!
# One phase map for the four holdouts with the table of 1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF

Four holdouts have this table, up to the names of the states and an exchange of left and right, started in another
state.  `PhaseMap.lean` gives the clock of the mirror image `H98843M` (`spec`), and `CP.halts_iff spec q` decides
halting from blank tape for every start state q.  So one map answers for all four; only the start differs.

| machine | start state of the phase map | theorem |
|---|---|---|
| 1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF | A | `halts_iff` |
| 1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD | F | `startF_halts_iff` |
| 1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA--- | B | `startB_halts_iff` |
| 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB--- | D | `startD_halts_iff` |

(The second also has its own copy of the map, in its own folder.)  Kernel only.
-/

namespace H98843B

open TM

/-- The table of 1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD. -/
def startF : H98843M.St → Bool → Option (Bool × Dir × H98843M.St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .L, .A)
  | .B, false => some (true, .R, .C) | .B, true => none
  | .C, false => some (true, .R, .D) | .C, true => some (true, .R, .A)
  | .D, false => some (true, .L, .E) | .D, true => some (true, .R, .F)
  | .E, false => some (true, .L, .C) | .E, true => some (true, .L, .E)
  | .F, false => some (false, .R, .C) | .F, true => some (false, .R, .D)

/-- The states of the proved table, as those of 1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD. -/
def toStartF : H98843M.St → H98843M.St
  | .A => .B | .B => .C | .C => .D | .D => .E | .E => .F | .F => .A

theorem startF_table : ∀ q b, startF (toStartF q) b = (H98843M.trans q b).map (fun t => (t.1, t.2.1.flip, toStartF t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD** halts from blank tape if and only if the orbit of the phase map from state F reaches `halt`. -/
theorem startF_halts_iff : Halts startF (blankCfg .A) ↔ ∃ n, CP.orb spec .F n = .halt :=
  (TM.halts_mirror H98843M.trans startF toStartF startF_table .F).trans (CP.halts_iff spec .F)

/-- The table of 1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---. -/
def startB : H98843M.St → Bool → Option (Bool × Dir × H98843M.St)
  | .A, false => some (true, .R, .B) | .A, true => some (true, .R, .E)
  | .B, false => some (true, .L, .C) | .B, true => some (true, .R, .D)
  | .C, false => some (true, .L, .A) | .C, true => some (true, .L, .C)
  | .D, false => some (false, .R, .A) | .D, true => some (false, .R, .B)
  | .E, false => some (true, .R, .F) | .E, true => some (false, .L, .E)
  | .F, false => some (true, .R, .A) | .F, true => none

/-- The states of the proved table, as those of 1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---. -/
def toStartB : H98843M.St → H98843M.St
  | .A => .F | .B => .A | .C => .B | .D => .C | .E => .D | .F => .E

theorem startB_table : ∀ q b, startB (toStartB q) b = (H98843M.trans q b).map (fun t => (t.1, t.2.1.flip, toStartB t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---** halts from blank tape if and only if the orbit of the phase map from state B reaches `halt`. -/
theorem startB_halts_iff : Halts startB (blankCfg .A) ↔ ∃ n, CP.orb spec .B n = .halt :=
  (TM.halts_mirror H98843M.trans startB toStartB startB_table .B).trans (CP.halts_iff spec .B)

/-- The table of 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---. -/
def startD : H98843M.St → Bool → Option (Bool × Dir × H98843M.St)
  | .A, false => some (true, .R, .B) | .A, true => some (true, .R, .A)
  | .B, false => some (true, .L, .C) | .B, true => some (true, .L, .E)
  | .C, false => some (true, .R, .A) | .C, true => some (true, .L, .D)
  | .D, false => some (false, .L, .B) | .D, true => some (false, .L, .C)
  | .E, false => some (true, .L, .F) | .E, true => some (false, .R, .E)
  | .F, false => some (true, .L, .B) | .F, true => none

/-- The states of the proved table, as those of 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---. -/
def toStartD : H98843M.St → H98843M.St
  | .A => .F | .B => .B | .C => .C | .D => .A | .E => .D | .F => .E

theorem startD_table : ∀ q b, startD (toStartD q) b = (H98843M.trans q b).map (fun t => (t.1, t.2.1, toStartD t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---** halts from blank tape if and only if the orbit of the phase map from state D reaches `halt`. -/
theorem startD_halts_iff : Halts startD (blankCfg .A) ↔ ∃ n, CP.orb spec .D n = .halt :=
  (TM.halts_rename H98843M.trans startD toStartD startD_table .D).trans (CP.halts_iff spec .D)

end H98843B
