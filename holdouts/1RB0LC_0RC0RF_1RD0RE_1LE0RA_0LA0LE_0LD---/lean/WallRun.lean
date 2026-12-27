import Machine
import TM.WallBlocks

/-!
# 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---: a long run without a halt, on lazy block lists

Written by `py/gen_wallrun.py` in the folder of 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---; do not edit by hand.

This machine is the marker counter of `tools/lean/TM/WallBlocks.lean` with `D` writing 0 on a 1 and `F` doing 0RA
on a 0 (frame-A table `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---`), started in state C (`step_wall`,
`init_wall`).  So a run of the lazy block lists there is a run of this machine (`bound_of_wall`).
`wall_kernel` is checked by Lean's kernel alone; `wall_native` uses `native_decide`, as does the long run in
`WallRunFar.lean`.
-/

namespace H173562

open TM

/-- The cell `D` writes on a 1, and `F` on a 0, in frame A. -/
def wv : WB.Var := ⟨false, (false, .R, .A)⟩

/-- Frame-A state to this machine's state. -/
def wsig : WB.St → St
  | .A => .D
  | .B => .E
  | .C => .A
  | .D => .B
  | .E => .C
  | .F => .F

/-- A frame-A configuration as a configuration of this machine, its mirror image. -/
def wimg (c : Cfg WB.St) : Cfg St := ⟨tail c.r, cons (c.r 0) c.l, wsig c.st⟩

theorem cons_head_tail' (s : Tape) : cons (s 0) (tail s) = s := by
  funext n; cases n <;> rfl

/-- One step of the machine is one step of the frame-A table. -/
theorem step_wall (c : Cfg WB.St) : TM.step trans (wimg c) = (TM.step (WB.trans wv) c).map wimg := by
  obtain ⟨l, r, q⟩ := c
  cases q <;> cases h : r 0 <;> simp [TM.step, wimg, trans, WB.trans, wv, wsig, h, cons_head_tail']

theorem steps_wall (n : Nat) (c : Cfg WB.St) :
    TM.steps trans n (wimg c) = (TM.steps (WB.trans wv) n c).map wimg := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    unfold TM.steps
    rw [step_wall]
    cases TM.step (WB.trans wv) c with
    | none => rfl
    | some c' => exact ih c'

/-- The run from blank tape is the image of the frame-A run from blank tape in state C. -/
theorem init_wall : wimg ⟨blank, blank, .C⟩ = init := by
  show (⟨blank, cons false blank, .A⟩ : Cfg St) = ⟨blank, blank, .A⟩
  rw [cons_false_blank]

/-- A bounded run of the lazy block lists is a bounded run of this machine. -/
theorem bound_of_wall {K N m f k : Nat} (h : WB.runs wv K N m f k (WB.start .C) = true) :
    ∃ c, steps N init = some c := by
  obtain ⟨d, hd⟩ := WB.bound h
  refine ⟨wimg d, ?_⟩
  rw [← init_wall]
  show TM.steps trans N _ = _
  rw [steps_wall]
  exact congrArg (Option.map wimg) hd

/-- **No halt in the first 10^12 steps** from blank tape (kernel). -/
theorem wall_kernel : ∃ c, steps (10 ^ 12) init = some c :=
  bound_of_wall (K := 0) (m := 1000) (f := 100) (k := 100) (by decide +kernel)

/-- **No halt in the first 10^100 steps** from blank tape (`native_decide`). -/
theorem wall_native : ∃ c, steps (10 ^ 100) init = some c :=
  bound_of_wall (K := 60) (m := 10000) (f := 200) (k := 10000) (by native_decide)

end H173562
