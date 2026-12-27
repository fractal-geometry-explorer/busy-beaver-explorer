import PhaseMap
import TM.SameTable

/-!
# One phase map for the two holdouts with the table of 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---

1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD has this table in a mirror, with the states renamed, started in state B.  `PhaseMap.lean` gives the clock of the
table (`spec`), and `CP.halts_iff spec q` decides halting from blank tape for every start state q.

| machine | start state of the phase map | theorem |
|---|---|---|
| 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA--- | A | `halts_iff` |
| 1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD | B | `startB_halts_iff` |

Kernel only.
-/

namespace H74449

open TM

/-- The table of 1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD. -/
def startB : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .L, .A)
  | .B, false => some (false, .R, .C) | .B, true => some (true, .R, .F)
  | .C, false => some (false, .L, .D) | .C, true => some (true, .R, .E)
  | .D, false => some (true, .L, .A) | .D, true => some (false, .R, .B)
  | .E, false => some (false, .R, .D) | .E, true => none
  | .F, false => some (true, .R, .A) | .F, true => some (true, .R, .D)

/-- The states of the proved table, as those of 1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD. -/
def toStartB : St → St
  | .A => .D | .B => .A | .C => .B | .D => .F | .E => .C | .F => .E

theorem startB_table : ∀ q b, startB (toStartB q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, toStartB t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD** halts from blank tape if and only if the orbit of the phase map from state B reaches `halt`. -/
theorem startB_halts_iff : Halts startB (blankCfg .A) ↔ ∃ n, CP.orb spec .B n = .halt :=
  (TM.halts_mirror trans startB toStartB startB_table .B).trans (CP.halts_iff spec .B)

end H74449
