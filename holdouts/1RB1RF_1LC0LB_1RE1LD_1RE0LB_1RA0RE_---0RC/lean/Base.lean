import Epoch

/-!
# The start-up of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC: from blank tape to the flip of width 13

At step 31,860,224 the run from blank tape is at the E→A flip of width 13: L is `Lf 13`, the head is at the seam in
state A, the window is GF ++ t ++ I0 with t = `0111000100010011` (the first node of the A-orbit `oA13`, the 26th of
`orbitsA`), and the block is the 7 base-3 digits of v = 1616 (`2122102` lowest first) followed by 2,668 zero words
and blank tape (`base`).  The run itself is evaluated on the list simulator of `TM/Fin.lean` by `native_decide`
(`base_eval`: 31.9 million steps are out of reach of the kernel's evaluator), so `base` trusts Lean's compiler as
well as the kernel; everything else here is kernel-checked.
-/

namespace H154101

open TM

/-- The words `xs` of L as a list of cells, nearest first. -/
def dwL : List Bool → List Bool
  | [] => []
  | x :: xs => Wd x ++ dwL xs

theorem app_dwL (xs : List Bool) (s : Tape) : app (dwL xs) s = dw xs s := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [dwL, dw_cons, ← app_app, ih]

theorem base_flatten_rep (m : Nat) (w : List Bool) (s : Tape) :
    app (List.replicate m w).flatten s = rep m w s := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, ← app_app, ih, rep_succ]

/-- The flip value of t at width 13. -/
def flipT13 : List Bool :=
  [false, true, true, true, false, false, false, true, false, false, false, true, false, false, true, true]

/-- The A-orbit that starts at the flip of width 13. -/
def oA13 : Orbit := orbitsA.getD 25 ⟨[], []⟩

theorem oA13_mem : oA13 ∈ orbitsA := by
  have h : 25 < orbitsA.length := by decide +kernel
  have e : oA13 = orbitsA[25] := by simp only [oA13, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  rw [e]; exact List.getElem_mem h

/-- The window at the flip of width 13. -/
def flipWin13 : List Bool :=
  [false, true, true, false, true, true, false, false, true, true, false, true, true, false, false, true, true, false,
    false, true, true, false, false, true, true, false, true, true] ++ flipT13 ++
  [false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true,
    false]

theorem oA13_win : wins (oA13.at 0) = flipWin13 := by decide +kernel

/-- The block's digits at the flip of width 13. -/
def dig13 : List Bool := ((num 7 1616).map wd).flatten

/-- The right list at step 31,860,224 (the last zero word's final 0 not yet visited). -/
def r13 : List Bool := flipWin13 ++ dig13 ++ (List.replicate 2667 zw).flatten ++ [false, true, true]

/-- 31,860,224 steps from blank tape, evaluated (compiled). -/
theorem base_eval : fsteps 31860224 (FCfg.blank St.A) =
    some ⟨dwL (fA (bin 14 (2 ^ 13))), r13, St.A⟩ := by
  native_decide

theorem r13_app : app r13 blank = app flipWin13 (blk (num 7 1616) (rep 2668 zw blank)) := by
  have hd : ∀ (ds : List Nat) (s : Tape), app ((ds.map wd).flatten) s = blk ds s := by
    intro ds s
    induction ds with
    | nil => rfl
    | cons d ds ih => simp only [List.map_cons, List.flatten_cons, ← app_app, ih, blk_cons]
  have e : rep 2668 zw blank = app ((List.replicate 2667 zw).flatten ++ [false, true, true]) blank := by
    rw [← app_app, base_flatten_rep, show (2668 : Nat) = 2667 + 1 from rfl, ← rep_app_comm]
    show rep 2667 zw (app zw blank) = rep 2667 zw (app [false, true, true] blank)
    rw [show app zw blank = app [false, true, true] (cons false blank) from rfl, cons_false_blank]
  rw [e, ← hd, app_app, app_app, r13, dig13]
  simp only [List.append_assoc]

/-- **The start-up**: from blank tape the run reaches the E→A flip of width 13, the window at the start of `oA13`
and the block `2122102` (base 3, lowest first) followed by 2,668 zero words. -/
theorem base : Reaches init ⟨Lf 13, app (wins (oA13.at 0)) (blk (num 7 1616) (rep 2668 zw blank)), .A⟩ := by
  have h := blank_reaches trans base_eval
  have e : (FCfg.mk (dwL (fA (bin 14 (2 ^ 13)))) r13 St.A).toCfg =
      ⟨Lf 13, app (wins (oA13.at 0)) (blk (num 7 1616) (rep 2668 zw blank)), .A⟩ := by
    simp only [FCfg.toCfg, app_dwL, oA13_win, r13_app]; rfl
  rw [e] at h
  exact ⟨_, h⟩

theorem num13 : num 7 1616 = [2, 1, 2, 2, 1, 0, 2] := by decide

end H154101
