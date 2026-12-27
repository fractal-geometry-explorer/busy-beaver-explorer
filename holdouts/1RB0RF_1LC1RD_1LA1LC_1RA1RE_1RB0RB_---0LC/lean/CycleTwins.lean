import Machine
import Sweep
import Cycle

/-! # The cycle of `Cycle.lean` for the two machines with the same table

1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD is this table with its states renamed, and
1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA is this table in a mirror with its states renamed.  A run of this table is, step by step, a run
of theirs, so `cycle` and `escape` hold for them, at the left end of the first and the right end of the second.
-/

namespace H103931

open TM

/-- The table of 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD. -/
def transB : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .E)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .R, .F)
  | .C, false => some (true, .L, .D)
  | .C, true => some (true, .R, .A)
  | .D, false => some (true, .L, .B)
  | .D, true => some (true, .L, .D)
  | .E, false => some (true, .R, .C)
  | .E, true => some (false, .R, .C)
  | .F, false => none
  | .F, true => some (false, .L, .D)

/-- The table of 1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA. -/
def transC : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .A)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .L, .F)
  | .C, false => some (true, .R, .A)
  | .C, true => some (true, .L, .D)
  | .D, false => some (true, .L, .B)
  | .D, true => some (true, .L, .E)
  | .E, false => some (true, .L, .C)
  | .E, true => some (false, .L, .C)
  | .F, false => none
  | .F, true => some (false, .R, .A)

def toB : St → St
  | .A => .B | .B => .C | .C => .D | .D => .A | .E => .E | .F => .F

def toC : St → St
  | .A => .B | .B => .C | .C => .A | .D => .D | .E => .E | .F => .F

theorem isB (q : St) (b : Bool) :
    transB (toB q) b = (trans q b).map (fun t => (t.1, t.2.1, toB t.2.2)) := by cases q <;> cases b <;> rfl

theorem isC (q : St) (b : Bool) :
    transC (toC q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, toC t.2.2)) := by cases q <;> cases b <;> rfl

/-- Steps carry over along a map of configurations. -/
theorem steps_map {δ' : St → Bool → Option (Bool × Dir × St)} {f : Config → Config}
    (h : ∀ c, TM.step δ' (f c) = (step c).map f) :
    ∀ (n : Nat) {c c' : Config}, steps n c = some c' → TM.steps δ' n (f c) = some (f c')
  | 0, _, _, e => by cases e; rfl
  | n + 1, c, c', e => by
    cases h1 : step c with
    | none =>
      have : steps (n + 1) c = none := by
        simp only [steps, TM.steps, show TM.step trans c = none from h1]
      rw [this] at e; cases e
    | some d =>
      rw [show steps (n + 1) c = steps n d from steps_succ_of_step trans n h1] at e
      rw [steps_succ_of_step δ' n (show TM.step δ' (f c) = some (f d) by rw [h, h1]; rfl)]
      exact steps_map h n e

theorem stepB (c : Config) : TM.step transB (renameCfg toB c) = (step c).map (renameCfg toB) :=
  step_renameCfg trans transB toB isB c

theorem stepC (c : Config) : TM.step transC (mirrorCfg toC c) = (step c).map (mirrorCfg toC) :=
  step_mirrorCfg trans transC toC isC c

theorem cycle_B (r : Nat) (fr : List (Nat × Nat)) (X : Tape) :
    TM.steps transB 381453 (renameCfg toB (SCfg.cfg ⟨[], 1, 6, endWord ++ (0, r) :: fr⟩ X)) =
      some (renameCfg toB (SCfg.cfg ⟨settled, 0, r, fr⟩ X)) := steps_map stepB _ (cycle r fr X)

theorem cycle_C (r : Nat) (fr : List (Nat × Nat)) (X : Tape) :
    TM.steps transC 381453 (mirrorCfg toC (SCfg.cfg ⟨[], 1, 6, endWord ++ (0, r) :: fr⟩ X)) =
      some (mirrorCfg toC (SCfg.cfg ⟨settled, 0, r, fr⟩ X)) := steps_map stepC _ (cycle r fr X)

theorem escape_B (X : Tape) :
    ∃ k, TM.steps transB k (renameCfg toB (SCfg.cfg ⟨[], 1, 6, endWord ++ (0, 0) :: exitWord⟩ X)) =
      some (renameCfg toB (SCfg.cfg ⟨[], 1, 6, otherWord⟩ X)) := by
  obtain ⟨k, hk⟩ := escape X; exact ⟨k, steps_map stepB k hk⟩

theorem escape_C (X : Tape) :
    ∃ k, TM.steps transC k (mirrorCfg toC (SCfg.cfg ⟨[], 1, 6, endWord ++ (0, 0) :: exitWord⟩ X)) =
      some (mirrorCfg toC (SCfg.cfg ⟨[], 1, 6, otherWord⟩ X)) := by
  obtain ⟨k, hk⟩ := escape X; exact ⟨k, steps_map stepC k hk⟩

#print axioms cycle
#print axioms never_halts_of_returns
#print axioms escape
#print axioms cycle_C

end H103931
