import PhaseMap
import TM.SameTable

/-!
# One phase map for the three holdouts with the table of 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE

Three holdouts have this table, up to the names of the states and an exchange of left and right, started in another
state.  `PhaseMap.lean` gives the clock of the table (`spec`), and `CP.halts_iff spec q` decides halting from blank
tape for every start state q.  So one map answers for all three; only the start differs.

| machine | start state of the phase map | theorem |
|---|---|---|
| 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE | A | `halts_iff` |
| 1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA--- | E | `startE_halts_iff` |
| 1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB--- | C | `startC_halts_iff` |

Kernel only.
-/

namespace H131953

open TM

/-- The table of 1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---. -/
def startE : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .R, .E)
  | .B, false => some (true, .L, .C) | .B, true => some (true, .R, .A)
  | .C, false => some (true, .L, .D) | .C, true => some (false, .L, .C)
  | .D, false => some (false, .R, .E) | .D, true => some (false, .L, .A)
  | .E, false => some (true, .R, .A) | .E, true => some (true, .R, .F)
  | .F, false => some (false, .R, .A) | .F, true => none

/-- The states of the proved table, as those of 1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---. -/
def toStartE : St → St
  | .A => .C | .B => .D | .C => .E | .D => .F | .E => .A | .F => .B

theorem startE_table : ∀ q b, startE (toStartE q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, toStartE t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---** halts from blank tape if and only if the orbit of the phase map from state E reaches `halt`. -/
theorem startE_halts_iff : Halts startE (blankCfg .A) ↔ ∃ n, CP.orb spec .E n = .halt :=
  (TM.halts_mirror trans startE toStartE startE_table .E).trans (CP.halts_iff spec .E)

/-- The table of 1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---. -/
def startC : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (true, .R, .F)
  | .B, false => some (true, .R, .C) | .B, true => some (false, .R, .A)
  | .C, false => some (true, .L, .D) | .C, true => some (true, .R, .B)
  | .D, false => some (true, .L, .E) | .D, true => some (false, .L, .D)
  | .E, false => some (false, .R, .A) | .E, true => some (false, .L, .B)
  | .F, false => some (false, .R, .B) | .F, true => none

/-- The states of the proved table, as those of 1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---. -/
def toStartC : St → St
  | .A => .D | .B => .E | .C => .A | .D => .F | .E => .B | .F => .C

theorem startC_table : ∀ q b, startC (toStartC q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, toStartC t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---** halts from blank tape if and only if the orbit of the phase map from state C reaches `halt`. -/
theorem startC_halts_iff : Halts startC (blankCfg .A) ↔ ∃ n, CP.orb spec .C n = .halt :=
  (TM.halts_mirror trans startC toStartC startC_table .C).trans (CP.halts_iff spec .C)

end H131953
