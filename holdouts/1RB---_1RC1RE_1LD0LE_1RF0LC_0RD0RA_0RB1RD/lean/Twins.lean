import Stack
import Machine

/-!
# The four holdouts with this table

1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD (this holdout, H78977 in `Machine.lean`),
1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC--- (H47099, the table of `Table.lean` itself),
1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA--- (H116343) and, mirrored, 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD--- (H145615)
are one table with the states renamed, started in different states.  The tables of the last two are copied below
exactly as generated in their own `lean/Machine.lean`.  `TM.halts_of_map` with `TM.renameCfg` or `TM.mirrorCfg` turns
each run from blank tape into a run of `Table.lean`'s table from blank tape in another state, which reaches a stack
after a few steps (`blank78977`, ...).  So `not_halts_from` of `Stack.lean` applies to each: if the orbit of the stack
map `phi` from that stack is defined for ever, the holdout does not halt.
-/

namespace H116343

/-- The states. -/
inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- The transition table of 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA--- (as in its `lean/Machine.lean`). -/
def trans : St → Bool → Option (Bool × TM.Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .E)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .L, .E)
  | .C, false => some (true, .R, .D)
  | .C, true => some (false, .L, .B)
  | .D, false => some (false, .R, .A)
  | .D, true => some (true, .R, .C)
  | .E, false => some (false, .R, .C)
  | .E, true => some (false, .R, .F)
  | .F, false => some (true, .R, .A)
  | .F, true => none

end H116343

namespace H145615

/-- The states. -/
inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- The transition table of 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD--- (as in its `lean/Machine.lean`). -/
def trans : St → Bool → Option (Bool × TM.Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .E)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .R, .A)
  | .C, false => some (false, .L, .D)
  | .C, true => some (true, .L, .B)
  | .D, false => some (true, .L, .A)
  | .D, true => some (true, .L, .E)
  | .E, false => some (false, .L, .B)
  | .E, true => some (false, .L, .F)
  | .F, false => some (true, .L, .D)
  | .F, true => none

end H145615

namespace H47099

open TM

/-- This table's states as H78977's: A D, B F, C B, D C, E E, F A. -/
def to78977 : St → H78977.St
  | .A => .D | .B => .F | .C => .B | .D => .C | .E => .E | .F => .A

/-- This table's states as H116343's: A C, B D, C A, D B, E E, F F. -/
def to116343 : St → H116343.St
  | .A => .C | .B => .D | .C => .A | .D => .B | .E => .E | .F => .F

/-- This table's states as H145615's (mirrored): A B, B C, C D, D A, E E, F F. -/
def to145615 : St → H145615.St
  | .A => .B | .B => .C | .C => .D | .D => .A | .E => .E | .F => .F

theorem iso78977 (q : St) (b : Bool) :
    H78977.trans (to78977 q) b = (trans q b).map (fun t => (t.1, t.2.1, to78977 t.2.2)) := by
  cases q <;> cases b <;> rfl

theorem iso116343 (q : St) (b : Bool) :
    H116343.trans (to116343 q) b = (trans q b).map (fun t => (t.1, t.2.1, to116343 t.2.2)) := by
  cases q <;> cases b <;> rfl

theorem iso145615 (q : St) (b : Bool) :
    H145615.trans (to145615 q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, to145615 t.2.2)) := by
  cases q <;> cases b <;> rfl

/-- 1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD halts from blank tape iff this table does from state F. -/
theorem halts78977_iff : Halts H78977.trans (blankCfg .A) ↔ Halts trans (blankCfg .F) :=
  (halts_of_map trans H78977.trans (renameCfg to78977) (step_renameCfg trans H78977.trans to78977 iso78977)
    (blankCfg .F)).symm

/-- 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA--- halts from blank tape iff this table does from state C. -/
theorem halts116343_iff : Halts H116343.trans (blankCfg .A) ↔ Halts trans (blankCfg .C) :=
  (halts_of_map trans H116343.trans (renameCfg to116343) (step_renameCfg trans H116343.trans to116343 iso116343)
    (blankCfg .C)).symm

/-- 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD--- halts from blank tape iff this table does from state D. -/
theorem halts145615_iff : Halts H145615.trans (blankCfg .A) ↔ Halts trans (blankCfg .D) := by
  have h := halts_of_map trans H145615.trans (mirrorCfg to145615)
    (step_mirrorCfg trans H145615.trans to145615 iso145615) (blankCfg .D)
  rw [mirrorCfg_blank] at h
  exact h.symm

/-- A run from blank tape that ends in state C at the right end of the tape `app l blank`, which is the stack `s`. -/
theorem reach {q : St} {n : Nat} (l : List Bool) (s : List Lv) (h : TM.fsteps trans n (FCfg.blank q) = some ⟨l, [], .C⟩)
    (w : List Bool) (hw : encL s = app w blank)
    (hp : l ++ List.replicate (w.length - l.length) false = w ++ List.replicate (l.length - w.length) false) :
    steps n (blankCfg q) = some (SC s) := by
  refine (blank_reaches trans h).trans ?_
  show some (⟨app l blank, app [] blank, .C⟩ : Config) = some ⟨encL s, blank, .C⟩
  rw [hw, app_blank_eq l w hp]
  rfl

/-- In state F (the run of 1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD): the stack [(8, 3)] at step 50. -/
theorem blankF : steps 50 (blankCfg .F) = some (SC [(8, 3)]) :=
  reach [true, false, true, false, true, false, true, true, true, true, true, true, true, true] [(8, 3)] (by decide) [true, false, true, false, true, false, true, true, true, true, true, true, true, true, false] rfl (by decide)

/-- In state A (the run of 1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---): the stack [(4, 3)] at step 32. -/
theorem blankA : steps 32 (blankCfg .A) = some (SC [(4, 3)]) :=
  reach [true, false, true, false, true, false, true, true, true, true] [(4, 3)] (by decide) [true, false, true, false, true, false, true, true, true, true, false] rfl (by decide)

/-- In state C (the run of 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---): the stack [(0, 11)] at step 171. -/
theorem blankC : steps 171 (blankCfg .C) = some (SC [(0, 11)]) :=
  reach [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] [(0, 11)] (by decide) [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false] rfl (by decide)

/-- In state D (the run of 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---, mirrored): the stack [(12, 3)] at step 78. -/
theorem blankD : steps 78 (blankCfg .D) = some (SC [(12, 3)]) :=
  reach [true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true] [(12, 3)] (by decide) [true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false] rfl (by decide)

/-- **1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD does not halt if the orbit of `phi` from [(8, 3)] is defined for
ever.** -/
theorem not_halts78977 (h : ∀ n, ∃ s, orbit phi [(8, 3)] n = some s) : ¬ Halts H78977.trans (blankCfg .A) := by
  rw [halts78977_iff]
  exact not_halts_from blankF h

/-- 1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC--- does not halt if the orbit of `phi` from [(4, 3)] is defined for ever. -/
theorem not_halts47099 (h : ∀ n, ∃ s, orbit phi [(4, 3)] n = some s) : ¬ Halts trans (blankCfg .A) :=
  not_halts_from blankA h

/-- 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA--- does not halt if the orbit of `phi` from [(0, 11)] is defined for
ever. -/
theorem not_halts116343 (h : ∀ n, ∃ s, orbit phi [(0, 11)] n = some s) : ¬ Halts H116343.trans (blankCfg .A) := by
  rw [halts116343_iff]
  exact not_halts_from blankC h

/-- 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD--- does not halt if the orbit of `phi` from [(12, 3)] is defined for
ever. -/
theorem not_halts145615 (h : ∀ n, ∃ s, orbit phi [(12, 3)] n = some s) : ¬ Halts H145615.trans (blankCfg .A) := by
  rw [halts145615_iff]
  exact not_halts_from blankD h

set_option maxRecDepth 100000 in
/-- The first 300 steps of the orbit from [(8, 3)] are defined (evaluated by the kernel). -/
theorem orbit78977_300 : (orbit phi [(8, 3)] 300).isSome = true := by decide

end H47099
