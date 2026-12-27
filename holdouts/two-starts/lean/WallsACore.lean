import TieRun
import TM.WallBlocks

/-!
# The run of 1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF on the lazy block lists of `TM.WallBlocks`

The machine `transY` it is tied to is 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE--- started in state C, with left and right exchanged, and
`tools/lean/TM/WallBlocks.lean` runs that table.  The tie costs at most a factor 5 in steps (`TieRun.runs`).
-/

namespace TwoStarts.WallsA

open TM

/-- The table 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE--- for the block lists. -/
def wv : WB.Var := ⟨true, (false, .R, .E)⟩

/-- The state of `transY` for each of its states. -/
def wsig : WB.St → St
  | .A => .E
  | .B => .F
  | .C => .A
  | .D => .B
  | .E => .D
  | .F => .C

/-- A configuration of that table as a configuration of `transY`. -/
def wimg (c : Cfg WB.St) : Cfg St := ⟨tail c.r, cons (c.r 0) c.l, wsig c.st⟩

theorem step_wall (c : Cfg WB.St) : TM.step transY (wimg c) = (TM.step (WB.trans wv) c).map wimg := by
  obtain ⟨l, r, q⟩ := c
  cases q <;> cases h : r 0 <;> simp [TM.step, wimg, transY, WB.trans, wv, wsig, h, CTL.cons_head_tail]

theorem steps_wall (n : Nat) (c : Cfg WB.St) :
    TM.steps transY n (wimg c) = (TM.steps (WB.trans wv) n c).map wimg := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    unfold TM.steps
    rw [step_wall]
    cases TM.step (WB.trans wv) c with
    | none => rfl
    | some c' => exact ih c'

theorem init_wall : wimg ⟨blank, blank, .C⟩ = blankCfg .A := by
  show (⟨tail blank, cons false blank, .A⟩ : Cfg St) = _
  rw [tail_blank, cons_false_blank]; rfl

theorem lengths : TieRun.check transX transY autL autR pairs 5 absS certs.flatten 7 = true := by decide +kernel

/-- If the block lists run `5 * a` steps, 1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF runs `a` steps from blank tape. -/
theorem bound_of_wall {a K m f k : Nat} (h : WB.runs wv K (5 * a) m f k (WB.start .C) = true) :
    ∃ c, steps transX a (blankCfg .A) = some c := by
  obtain ⟨d, hd⟩ := WB.bound h
  refine TieRun.runs closed starts lengths a (5 * a) (d := blankCfg .A) ⟨⟨0, rfl⟩, rfl, rfl, by decide⟩ (Nat.le_refl _)
    ⟨wimg d, ?_⟩
  rw [← init_wall, steps_wall]
  exact congrArg (Option.map wimg) hd

/-- **No halt of 1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF in the first 10^12 steps** (kernel). -/
theorem wall_kernel : ∃ c, steps transX (10 ^ 12) (blankCfg .A) = some c :=
  bound_of_wall (K := 0) (m := 1000) (f := 100) (k := 100) (by decide +kernel)

end TwoStarts.WallsA
