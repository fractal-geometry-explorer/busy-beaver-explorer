import PhaseMap
import TM.SameTable

/-!
# One phase map for the four holdouts with the table of 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---

Four holdouts have this table, up to the names of the states and an exchange of left and right, started in another
state.  `PhaseMap.lean` gives the clock of the table (`spec`), and `CP.halts_iff spec q` decides halting from blank
tape for every start state q.  So one map answers for all four; only the start differs.

| machine | start state of the phase map | theorem |
|---|---|---|
| 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC--- | A | `halts_iff` |
| 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB--- | B | `startB_halts_iff` |
| 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA--- | C | `startC_halts_iff` |
| 1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB--- | E | `startE_halts_iff` |

Kernel only.
-/

namespace H130046

open TM

/-- The table of 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---. -/
def startB : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .R, .B)
  | .B, false => some (true, .L, .C) | .B, true => some (false, .L, .E)
  | .C, false => some (true, .R, .D) | .C, true => some (true, .L, .B)
  | .D, false => some (true, .R, .A) | .D, true => some (false, .R, .D)
  | .E, false => some (true, .L, .B) | .E, true => some (false, .L, .F)
  | .F, false => some (false, .L, .B) | .F, true => none

/-- The states of the proved table, as those of 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---. -/
def toStartB : St → St
  | .A => .D | .B => .A | .C => .B | .D => .C | .E => .E | .F => .F

theorem startB_table : ∀ q b, startB (toStartB q) b = (trans q b).map (fun t => (t.1, t.2.1, toStartB t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---** halts from blank tape if and only if the orbit of the phase map from state B reaches `halt`. -/
theorem startB_halts_iff : Halts startB (blankCfg .A) ↔ ∃ n, CP.orb spec .B n = .halt :=
  (TM.halts_rename trans startB toStartB startB_table .B).trans (CP.halts_iff spec .B)

/-- The table of 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---. -/
def startC : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .R, .E)
  | .B, false => some (true, .L, .C) | .B, true => some (true, .R, .A)
  | .C, false => some (true, .L, .D) | .C, true => some (false, .L, .C)
  | .D, false => some (true, .L, .A) | .D, true => some (false, .L, .A)
  | .E, false => some (true, .R, .A) | .E, true => some (false, .R, .F)
  | .F, false => some (false, .R, .A) | .F, true => none

/-- The states of the proved table, as those of 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---. -/
def toStartC : St → St
  | .A => .C | .B => .D | .C => .A | .D => .B | .E => .E | .F => .F

theorem startC_table : ∀ q b, startC (toStartC q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, toStartC t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---** halts from blank tape if and only if the orbit of the phase map from state C reaches `halt`. -/
theorem startC_halts_iff : Halts startC (blankCfg .A) ↔ ∃ n, CP.orb spec .C n = .halt :=
  (TM.halts_mirror trans startC toStartC startC_table .C).trans (CP.halts_iff spec .C)

/-- The table of 1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---. -/
def startE : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .R, .F)
  | .B, false => some (true, .R, .C) | .B, true => some (false, .R, .A)
  | .C, false => some (true, .L, .D) | .C, true => some (true, .R, .B)
  | .D, false => some (true, .L, .E) | .D, true => some (false, .L, .D)
  | .E, false => some (true, .L, .B) | .E, true => some (false, .L, .B)
  | .F, false => some (false, .R, .B) | .F, true => none

/-- The states of the proved table, as those of 1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---. -/
def toStartE : St → St
  | .A => .D | .B => .E | .C => .B | .D => .C | .E => .A | .F => .F

theorem startE_table : ∀ q b, startE (toStartE q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, toStartE t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---** halts from blank tape if and only if the orbit of the phase map from state E reaches `halt`. -/
theorem startE_halts_iff : Halts startE (blankCfg .A) ↔ ∃ n, CP.orb spec .E n = .halt :=
  (TM.halts_mirror trans startE toStartE startE_table .E).trans (CP.halts_iff spec .E)

end H130046
