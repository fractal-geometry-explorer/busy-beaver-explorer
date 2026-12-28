import Machine
import Sea

/-!
# 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD: 10^15 steps without a halt

The rule of `Sea.lean` for this machine (`rule`), the first moment in its run from which the rule is used (`start_ok`), and the
run from there: every round trip from step 31,006 on is made by the big-number rule, about half as many of them at once as there are slots.
The same `Sea.lean` serves 1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC.
-/

namespace H87199

open TM Sea

/-- Slots, carried words and states for `Sea.lean`. -/
def dat : Dat St where
  blk m := bif m then [true, false, true, false, false, false] else [true, false, true, false, true, false]
  pre m := bif m then [false] else [false, false, true, true, false]
  mst m := bif m then .B else .F
  car m := bif m then [] else [true, false, true, false]
  R := .B

theorem rule : Rule trans dat where
  left m s L Y := by cases m <;> cases s <;> rfl
  right m s L Y := by cases m <;> cases s <;> rfl
  turn m L := by
    cases m
    · exact ⟨10, by omega, by
        rw [show app (X (!false)) blank = app (X true ++ [false]) blank from same0_ok _ _ rfl]; rfl⟩
    · exact ⟨14, by omega, by
        rw [show app (X (!true)) blank = app (X false ++ [false]) blank from same0_ok _ _ rfl]; rfl⟩

/-- The zone at step 31,006. -/
def z0 : List Bool := [false, false, true, false, true, false, true]

/-- The 40 slots at step 31,006, as a number (`Sea.cf`). -/
def u0 : Nat := 622787100673

def startOk : Bool :=
  match TM.fsteps trans 31006 (FCfg.blank .A) with
  | some c => decide (c.st = .B) && (same0 c.l (cells dat (up (u0 >>> 2) 40) ++ z0) && same0 c.r (dat.pre true ++ X true))
  | none => false

theorem start_of {n : Nat} {c : FCfg St} (h : TM.fsteps trans n (FCfg.blank .A) = some c) (h1 : c.st = .B)
    (h2 : same0 c.l (cells dat (up (u0 >>> 2) 40) ++ z0) = true) (h3 : same0 c.r (dat.pre true ++ X true) = true) :
    TM.steps trans n (blankCfg .A) = some (cf dat u0 42 z0) := by
  rw [blank_reaches _ h]
  have e : cf dat u0 42 z0 = ⟨blks dat (up (u0 >>> 2) 40) (app z0 blank), app (dat.pre true) (app (X true) blank), .B⟩ := rfl
  rw [e, blks_cells, ← app_append, ← app_append, ← same0_ok _ _ h2, ← same0_ok _ _ h3, ← h1]
  rfl

theorem start_ok : TM.steps trans 31006 (blankCfg .A) = some (cf dat u0 42 z0) := by
  have h : startOk = true := by native_decide
  unfold startOk at h
  revert h
  generalize 31006 = n
  intro h
  cases hf : TM.fsteps trans n (FCfg.blank .A) with
  | none => rw [hf] at h; simp at h
  | some c =>
    rw [hf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact start_of hf h.1 h.2.1 h.2.2

/-- A run of the big-number rule to `N` steps is a run of the machine. -/
theorem runs_of_go {N R : Nat} (h : go trans dat 50000 (build trans dat 50000 R z0) N 600 u0 42 0 z0 = true) : ∃ c, steps N init = some c := by
  obtain ⟨c, hc⟩ := go_ok rule h
  have h1 := steps_seq trans start_ok hc
  rw [Nat.add_comm] at h1
  exact steps_le trans h1

/-- **10^15 steps from blank tape without a halt**, by compiled evaluation (`native_decide`). -/
theorem blank_runs_1e15 : ∃ c, steps (10 ^ 15) init = some c :=
  runs_of_go (R := 36) (by native_decide)

end H87199
