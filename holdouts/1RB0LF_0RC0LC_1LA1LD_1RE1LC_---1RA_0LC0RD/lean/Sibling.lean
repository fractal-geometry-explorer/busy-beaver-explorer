import Pass
import TM.Insert

/-!
# The wall map carries over to 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD

`1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` (bbchallenge id 175040) is this machine's table mirrored and renamed
(A→B, B→C, C→A, D, E and F unchanged), so it is this table started in state C. The rules of `Walls.lean` and the
pass map of `Pass.lean` are about the table and hold for every wall list, so they apply unchanged. What is new is the
way in from blank tape in state C (step 81,671) and the 99 passes from there. At their end the head passes two walls
and reaches a third, digit 9, with no block on its left where it needs one (`stuck_there`): there the pass map stops.

`birth_crowd_halts` and `crowd_halts` are two wall lists that do halt: walls standing against each other, without a
block between them. So "no wall list halts" is false, and a proof that either machine runs forever has to use how
far apart the walls are.
-/

namespace H66058

open TM

set_option maxRecDepth 100000 in
/-- Started in state C, the table is at a record of the wall model with three walls after 81,671 steps. -/
theorem fromC_reach : steps 81671 (blankCfg .C) = some (record 2 12 [(1, 30), (4, 20), (1, 2)]) := by
  rw [record_eq]
  exact blank_reaches trans (by decide +kernel)

set_option maxRecDepth 200000 in
/-- 99 passes of the wall map from there. -/
theorem fromC_passes : steps 99696 (record 2 12 [(1, 30), (4, 20), (1, 2)]) =
    some (record 1 72 [(0, 7), (3, 14), (9, 0)]) :=
  passN_spec 99 2 12 _ 1 72 _ 99696 (by decide +kernel)

theorem fromC_total : steps 181367 (blankCfg .C) = some (record 1 72 [(0, 7), (3, 14), (9, 0)]) :=
  steps_congr trans (a := 81671 + 99696) (by decide) (steps_seq trans fromC_reach fromC_passes)

/-- There the pass map stops: the third wall has no block on its left. -/
theorem stuck_there : pass 1 72 [(0, 7), (3, 14), (9, 0)] = none := rfl

theorem halts_list (n : Nat) (c : FCfg St)
    (h : (fsteps n c).any (fun d => (TM.fstep trans d).isNone) = true) : Halts trans c.toCfg := by
  cases e : fsteps n c with
  | none => rw [e] at h; cases h
  | some d =>
    rw [e] at h
    refine ⟨n, d.toCfg, ?_, ?_⟩
    · rw [FCfg.steps_eq]; exact congrArg (Option.map FCfg.toCfg) e
    · rw [FCfg.step_eq, Option.isNone_iff_eq_none.mp h]; rfl

/-- Four touching walls (8, 2, 5, 0 from the left) when the left end is 111111, the start of a birth: it halts. -/
theorem birth_crowd_halts : Halts trans (record 1 12 [(0, 0), (5, 0), (2, 0), (8, 10)]) := by
  rw [record_eq]
  exact halts_list 3572 _ (by decide +kernel)

/-- Ten touching walls halt without any birth. -/
theorem crowd_halts : Halts trans
    (record 0 1 [(1, 0), (0, 0), (5, 0), (1, 0), (0, 0), (2, 0), (7, 0), (6, 0), (9, 0), (0, 12)]) := by
  rw [record_eq]
  exact halts_list 6851 _ (by decide +kernel)

end H66058

namespace H175040

open TM

/-- The transition table of 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD (the states are those of `H66058`). -/
def trans : H66058.St → Bool → Option (Bool × Dir × H66058.St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .D)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .R, .F)
  | .C, false => some (false, .L, .A)
  | .C, true => some (false, .R, .A)
  | .D, false => some (true, .L, .E)
  | .D, true => some (true, .R, .A)
  | .E, false => none
  | .E, true => some (true, .L, .B)
  | .F, false => some (false, .R, .A)
  | .F, true => some (false, .L, .D)

/-- The state of 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD that plays the part of a state of `H66058`. -/
def ren : H66058.St → H66058.St
  | .A => .B | .B => .C | .C => .A | .D => .D | .E => .E | .F => .F

theorem step_mirror (c : H66058.Config) :
    step trans (mirrorCfg ren c) = (H66058.step c).map (mirrorCfg ren) :=
  step_mirrorCfg H66058.trans trans ren (by intro q b; cases q <;> cases b <;> rfl) c

theorem steps_mirror (n : Nat) (c : H66058.Config) :
    steps trans n (mirrorCfg ren c) = (H66058.steps n c).map (mirrorCfg ren) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h1 := step_mirror c
    simp only [H66058.step] at h1
    simp only [H66058.steps, steps, h1]
    cases step H66058.trans c with
    | none => rfl
    | some c' => exact ih c'

/-- The mirrored record: the head in state A at the left end, the wall nearest the head first in `ws`. -/
def record (lam n0 : Nat) (ws : List (Nat × Nat)) : Cfg H66058.St := mirrorCfg ren (H66058.record lam n0 ws)

/-- **One pass** (left-end visit to left-end visit) is one step of the same wall map, for every wall list. -/
theorem pass_spec (lam n0 : Nat) (ws : List (Nat × Nat)) (lam' n0' : Nat) (ws' : List (Nat × Nat)) (S : Nat)
    (hlt : ∀ p ∈ ws, p.1 < 10) (h : H66058.pass lam n0 ws = some (lam', n0', ws', S)) :
    steps trans S (record lam n0 ws) = some (record lam' n0' ws') := by
  unfold record
  rw [steps_mirror]
  exact congrArg (Option.map _) (H66058.pass_spec lam n0 ws lam' n0' ws' S hlt h)

/-- From blank tape: 181,367 steps without a halt, ending at a record with three walls. -/
theorem reach_total : steps trans 181367 (blankCfg .A) =
    some (record 1 72 [(0, 7), (3, 14), (9, 0)]) := by
  have h := steps_mirror 181367 (blankCfg .C)
  rw [mirrorCfg_blank] at h
  exact h.trans (congrArg (Option.map _) H66058.fromC_total)

/-- The machine halts from blank tape iff the table of `H66058` halts from this record. -/
theorem halts_iff : Halts trans (blankCfg .A) ↔
    Halts H66058.trans (H66058.record 1 72 [(0, 7), (3, 14), (9, 0)]) := by
  rw [← halts_iff_of_steps' H66058.trans H66058.fromC_total,
    halts_of_map H66058.trans trans (mirrorCfg ren) step_mirror, mirrorCfg_blank]
  exact Iff.rfl

end H175040
