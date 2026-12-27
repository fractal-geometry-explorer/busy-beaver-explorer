import Machine
import Sea

/-!
# 1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC: 10^15 steps without a halt

The rule of `Sea.lean` for this machine (`rule`), the first moment in its run from which the rule is used (`start_ok`), and the
run from there: every round trip from step 34,604 on is made by the big-number rule, about half as many of them at once as there are slots.
The same `Sea.lean` serves 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD.  This machine is read in a mirror (`mtrans`).
-/

namespace H172963

open TM Sea

/-- The table read in a mirror: this machine's zone is at the right end of the tape, and `Sea.lean` has it at the left. -/
def mtrans (q : St) (b : Bool) : Option (Bool × Dir × St) := (trans q b).map fun t => (t.1, t.2.1.flip, t.2.2)

theorem mirror_steps (n : Nat) (c : Config) : TM.steps mtrans n (mirrorCfg id c) = (steps n c).map (mirrorCfg id) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [TM.steps, steps, TM.steps, step_mirrorCfg trans mtrans id (fun _ _ => rfl) c]
    cases TM.step trans c with
    | none => rfl
    | some c' => exact ih c'

/-- Slots, carried words and states for `Sea.lean`. -/
def dat : Dat St where
  blk m := bif m then [false, true, false, false, false, true] else [false, true, false, true, false, true]
  pre m := bif m then [true, false] else [true, true, false, true, true, false]
  mst m := bif m then .D else .B
  car m := bif m then [true] else [true, false, true, false, true]
  R := .C

theorem rule : Rule mtrans dat where
  left m s L Y := by cases m <;> cases s <;> rfl
  right m s L Y := by cases m <;> cases s <;> rfl
  turn m L := by
    cases m
    · exact ⟨11, by omega, by
        rw [show app (X (!false)) blank = app (X true ++ [false]) blank from same0_ok _ _ rfl]; rfl⟩
    · exact ⟨15, by omega, by
        rw [show app (X (!true)) blank = app (X false ++ [false]) blank from same0_ok _ _ rfl]; rfl⟩

/-- The zone at step 34,604. -/
def z0 : List Bool := [false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, true]

/-- The 42 slots at step 34,604, as a number (`Sea.cf`). -/
def u0 : Nat := 17590396492185

def startOk : Bool :=
  match TM.fsteps mtrans 34604 (FCfg.blank .A) with
  | some c => decide (c.st = .D) && (same0 c.l (cells dat (up (u0 >>> 2) 42) ++ z0) && same0 c.r (dat.pre true ++ X true))
  | none => false

theorem start_of {n : Nat} {c : FCfg St} (h : TM.fsteps mtrans n (FCfg.blank .A) = some c) (h1 : c.st = .D)
    (h2 : same0 c.l (cells dat (up (u0 >>> 2) 42) ++ z0) = true) (h3 : same0 c.r (dat.pre true ++ X true) = true) :
    TM.steps mtrans n (blankCfg .A) = some (cf dat u0 44 z0) := by
  rw [blank_reaches _ h]
  have e : cf dat u0 44 z0 = ⟨blks dat (up (u0 >>> 2) 42) (app z0 blank), app (dat.pre true) (app (X true) blank), .D⟩ := rfl
  rw [e, blks_cells, ← app_append, ← app_append, ← same0_ok _ _ h2, ← same0_ok _ _ h3, ← h1]
  rfl

theorem start_ok : TM.steps mtrans 34604 (blankCfg .A) = some (cf dat u0 44 z0) := by
  have h : startOk = true := by native_decide
  unfold startOk at h
  revert h
  generalize 34604 = n
  intro h
  cases hf : TM.fsteps mtrans n (FCfg.blank .A) with
  | none => rw [hf] at h; simp at h
  | some c =>
    rw [hf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact start_of hf h.1 h.2.1 h.2.2

/-- A run of the big-number rule to `N` steps is a run of the machine. -/
theorem runs_of_go {N R : Nat} (h : go mtrans dat 50000 (build mtrans dat 50000 R z0) N 600 u0 44 0 z0 = true) : ∃ c, steps N init = some c := by
  obtain ⟨c, hc⟩ := go_ok rule h
  have h1 := steps_seq mtrans start_ok hc
  rw [Nat.add_comm] at h1
  obtain ⟨c', h2⟩ := steps_le mtrans h1
  have h3 := mirror_steps N init
  rw [show mirrorCfg id init = blankCfg St.A from mirrorCfg_blank id St.A, h2] at h3
  cases h4 : steps N init with
  | none => rw [h4] at h3; simp at h3
  | some c => exact ⟨c, rfl⟩

/-- **10^15 steps from blank tape without a halt**, by compiled evaluation (`native_decide`). -/
theorem blank_runs_1e15 : ∃ c, steps (10 ^ 15) init = some c :=
  runs_of_go (R := 36) (by native_decide)

end H172963
