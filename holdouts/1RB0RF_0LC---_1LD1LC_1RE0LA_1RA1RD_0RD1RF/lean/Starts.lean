import Runs
import TM.SameTable

/-!
# The list rules for the four holdouts with this table

Three more holdouts have the table of 1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF, up to the names of the states and an exchange of left and
right, started in another state. `Runs.lean` covers all four: only the mode in which the empty lists start differs.

| machine | start | theorems |
|---|---|---|
| 1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF | A | `halts_iff_runs`, `halt_needs_cut` |
| 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF | E | `startE_halts_iff`, `startE_needs_cut` |
| 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF | D | `startD_halts_iff`, `startD_needs_cut` |
| 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF | C | `startC_halts_iff`, `startC_needs_cut` |

Kernel only.
-/

namespace H83242

open TM

/-- The table of 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF. -/
def startE : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (true, .R, .E)
  | .B, false => some (true, .R, .C) | .B, true => some (false, .R, .F)
  | .C, false => some (false, .L, .D) | .C, true => none
  | .D, false => some (true, .L, .E) | .D, true => some (true, .L, .D)
  | .E, false => some (true, .R, .A) | .E, true => some (false, .L, .B)
  | .F, false => some (false, .R, .E) | .F, true => some (true, .R, .F)

/-- The states of the proved table, as those of 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF. -/
def toStartE : St → St
  | .A => .B | .B => .C | .C => .D | .D => .E | .E => .A | .F => .F

theorem startE_table : ∀ q b, startE (toStartE q) b = (trans q b).map (fun t => (t.1, t.2.1, toStartE t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF** halts from blank tape if and only if the list rules stop from the empty lists in mode E. -/
theorem startE_halts_iff : Halts startE (blankCfg .A) ↔ ∃ n, orbit next ⟨.E, [], []⟩ n = none :=
  (TM.halts_rename trans startE toStartE startE_table .E).trans
    ((cfg_blank .E) ▸ halts_iff_from ⟨.E, [], []⟩)

theorem startE_needs_cut (h : Halts startE (blankCfg .A)) :
    ∃ n s, orbit next ⟨.E, [], []⟩ n = some s ∧ BadCut s :=
  halt_needs_cut_blank .E ((TM.halts_rename trans startE toStartE startE_table .E).1 h)

/-- The table of 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF. -/
def startD : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .L, .C)
  | .B, false => some (true, .R, .C) | .B, true => some (true, .R, .A)
  | .C, false => some (true, .R, .D) | .C, true => some (false, .R, .F)
  | .D, false => some (false, .L, .E) | .D, true => none
  | .E, false => some (true, .L, .A) | .E, true => some (true, .L, .E)
  | .F, false => some (false, .R, .A) | .F, true => some (true, .R, .F)

/-- The states of the proved table, as those of 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF. -/
def toStartD : St → St
  | .A => .C | .B => .D | .C => .E | .D => .A | .E => .B | .F => .F

theorem startD_table : ∀ q b, startD (toStartD q) b = (trans q b).map (fun t => (t.1, t.2.1, toStartD t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF** halts from blank tape if and only if the list rules stop from the empty lists in mode D. -/
theorem startD_halts_iff : Halts startD (blankCfg .A) ↔ ∃ n, orbit next ⟨.D, [], []⟩ n = none :=
  (TM.halts_rename trans startD toStartD startD_table .D).trans
    ((cfg_blank .D) ▸ halts_iff_from ⟨.D, [], []⟩)

theorem startD_needs_cut (h : Halts startD (blankCfg .A)) :
    ∃ n s, orbit next ⟨.D, [], []⟩ n = some s ∧ BadCut s :=
  halt_needs_cut_blank .D ((TM.halts_rename trans startD toStartD startD_table .D).1 h)

/-- The table of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF. -/
def startC : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (true, .R, .A)
  | .B, false => some (true, .L, .C) | .B, true => some (false, .R, .D)
  | .C, false => some (true, .L, .D) | .C, true => some (true, .L, .B)
  | .D, false => some (true, .L, .E) | .D, true => some (false, .L, .F)
  | .E, false => some (false, .R, .A) | .E, true => none
  | .F, false => some (false, .L, .B) | .F, true => some (true, .L, .F)

/-- The states of the proved table, as those of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF. -/
def toStartC : St → St
  | .A => .D | .B => .E | .C => .A | .D => .B | .E => .C | .F => .F

theorem startC_table : ∀ q b, startC (toStartC q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, toStartC t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF** halts from blank tape if and only if the list rules stop from the empty lists in mode C. -/
theorem startC_halts_iff : Halts startC (blankCfg .A) ↔ ∃ n, orbit next ⟨.C, [], []⟩ n = none :=
  (TM.halts_mirror trans startC toStartC startC_table .C).trans
    ((cfg_blank .C) ▸ halts_iff_from ⟨.C, [], []⟩)

theorem startC_needs_cut (h : Halts startC (blankCfg .A)) :
    ∃ n s, orbit next ⟨.C, [], []⟩ n = some s ∧ BadCut s :=
  halt_needs_cut_blank .C ((TM.halts_mirror trans startC toStartC startC_table .C).1 h)

#print axioms startE_halts_iff
#print axioms startE_needs_cut
#print axioms startD_halts_iff
#print axioms startD_needs_cut
#print axioms startC_halts_iff
#print axioms startC_needs_cut

end H83242
