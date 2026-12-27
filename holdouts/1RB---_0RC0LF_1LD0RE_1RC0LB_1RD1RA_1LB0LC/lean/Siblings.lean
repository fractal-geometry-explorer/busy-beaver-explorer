import Engine
import RoundRun
import TM.Insert

/-!
# The same table started in another state: two more holdouts

`1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB` and `1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---` are this machine's table
with the states renamed (the second one also with left and right exchanged); their runs from blank tape are this
table's runs from blank tape in state D and in state C. The run of `Engine.lean` is proved for every start
(`halts_iff_at`), so each of them halts if and only if that run stops when started on the empty tape in that state.
-/

namespace H29687SibD

open TM

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- The table of 1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB, as generated in its own folder. -/
def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .C)
  | .B, false => some (true, .L, .A)
  | .B, true => some (false, .R, .D)
  | .C, false => some (false, .R, .B)
  | .C, true => some (false, .L, .F)
  | .D, false => some (true, .R, .A)
  | .D, true => some (true, .R, .E)
  | .E, false => some (true, .R, .C)
  | .E, true => none
  | .F, false => some (true, .L, .C)
  | .F, true => some (false, .L, .B)

/-- The states of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC as states of this machine (with left and right kept). -/
def ρ : H29687.St → St
  | .A => .E | .B => .C | .C => .B | .D => .A | .E => .D | .F => .F

theorem trans_rename (q : H29687.St) (b : Bool) :
    trans (ρ q) b = (H29687.trans q b).map (fun t => (t.1, t.2.1, ρ t.2.2)) := by
  cases q <;> cases b <;> rfl

/-- **1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB halts from blank tape if and only if the accelerated run, started in state D, stops.** -/
theorem halts_iff : TM.Halts trans (blankCfg .A) ↔ ∃ k, runP H29687.trans H29687.ws H29687.jump k (H29687.startAt .D) = true := by
  rw [← H29687.halts_iff_at]
  exact (TM.halts_of_map H29687.trans trans (renameCfg ρ) (step_renameCfg H29687.trans trans ρ trans_rename)
    (blankCfg .D)).symm

/-- The same with the run that jumps over whole rounds (`RoundRun.lean`). -/
theorem halts_iff_stops : TM.Halts trans (blankCfg .A) ↔ ∃ f, H29687.stops f (H29687.begin .D) = true :=
  halts_iff.trans ((H29687.halts_iff_at .D).symm.trans (H29687.halts_iff_stops .D))

end H29687SibD

#print axioms H29687SibD.halts_iff
#print axioms H29687SibD.halts_iff_stops

namespace H29687SibC

open TM

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- The table of 1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---, as generated in its own folder. -/
def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .C)
  | .B, false => some (true, .L, .A)
  | .B, true => some (false, .R, .D)
  | .C, false => some (true, .L, .B)
  | .C, true => some (true, .L, .F)
  | .D, false => some (false, .L, .A)
  | .D, true => some (false, .R, .E)
  | .E, false => some (true, .R, .D)
  | .E, true => some (false, .R, .A)
  | .F, false => some (true, .L, .D)
  | .F, true => none

/-- The states of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC as states of this machine (mirrored (left and right exchanged)). -/
def ρ : H29687.St → St
  | .A => .F | .B => .D | .C => .A | .D => .B | .E => .C | .F => .E

theorem trans_rename (q : H29687.St) (b : Bool) :
    trans (ρ q) b = (H29687.trans q b).map (fun t => (t.1, t.2.1.flip, ρ t.2.2)) := by
  cases q <;> cases b <;> rfl

theorem mirror_blank : mirrorCfg ρ (blankCfg (.C : H29687.St)) = blankCfg .A := by
  show (⟨tail blank, cons (blank 0) blank, St.A⟩ : Cfg St) = ⟨blank, blank, St.A⟩
  rw [tail_blank]; congr 1; exact cons_false_blank

/-- **1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD--- halts from blank tape if and only if the accelerated run, started in state C, stops.** -/
theorem halts_iff : TM.Halts trans (blankCfg .A) ↔ ∃ k, runP H29687.trans H29687.ws H29687.jump k (H29687.startAt .C) = true := by
  rw [← H29687.halts_iff_at]
  have h := TM.halts_of_map H29687.trans trans (mirrorCfg ρ) (step_mirrorCfg H29687.trans trans ρ trans_rename)
    (blankCfg .C)
  rw [mirror_blank] at h
  exact h.symm

/-- The same with the run that jumps over whole rounds (`RoundRun.lean`). -/
theorem halts_iff_stops : TM.Halts trans (blankCfg .A) ↔ ∃ f, H29687.stops f (H29687.begin .C) = true :=
  halts_iff.trans ((H29687.halts_iff_at .C).symm.trans (H29687.halts_iff_stops .C))

end H29687SibC

#print axioms H29687SibC.halts_iff
#print axioms H29687SibC.halts_iff_stops
