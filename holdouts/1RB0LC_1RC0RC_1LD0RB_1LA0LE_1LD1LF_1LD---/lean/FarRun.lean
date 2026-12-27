import FastRun
import TM.Insert

/-!
# Long proved runs from both starts

The table of 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- started in state A (this machine) and in state D: in a mirror,
that is 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---.  `FastRun.lean` replays the proved rules of the counter on the exact
item lists; the numbers of carries ahead then give the number of steps.  Here a short replay of each run;
`FarRunBig.lean` has a long one.
-/

namespace H83065

open TM

/-! ## The start in state D -/

/-- The left tape after 4,633 steps from blank tape in state D, nearest cell first. -/
def startLD : List Bool := [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, true, false, false, true]

def itsD : List It := [.d true 1 1, .d true 1 8, .d false 7 11, .d true 12 2]

theorem startD_fsteps : TM.fsteps trans 4633 (FCfg.blank .D) = some ⟨startLD, [], .B⟩ := by decide +kernel

set_option maxRecDepth 100000 in
theorem startD_left : app startLD blank =
    rep 9 [false, true] (cons false (cons false (cons false (rep 12 [false, true] (enc itsD blank))))) := rfl

theorem startD_reach : Reach (blankCfg .D) (Kc itsD 12 9) := by
  have h := TM.blank_reaches trans startD_fsteps
  refine ⟨4633, ?_⟩
  show TM.steps trans 4633 (blankCfg .D) = _
  rw [h]; simp only [FCfg.toCfg, Kc, startD_left]; rfl

end H83065

/-! ## 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---, the same table in a mirror -/

namespace H131775

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- The table of 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---, as in that folder's `Machine.lean`. -/
def trans : St → Bool → Option (Bool × TM.Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .E)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .R, .D)
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .L, .D)
  | .D, false => some (true, .R, .A)
  | .D, true => some (false, .L, .C)
  | .E, false => some (true, .R, .A)
  | .E, true => some (true, .R, .F)
  | .F, false => some (true, .R, .A)
  | .F, true => none

/-- State names: this table's state for each state of 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---. -/
def ren : H83065.St → St
  | .A => .B | .B => .C | .C => .D | .D => .A | .E => .E | .F => .F

theorem table : ∀ q b, trans (ren q) b = (H83065.trans q b).map (fun t => (t.1, t.2.1.flip, ren t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

theorem steps_mirror (n : Nat) (c : TM.Cfg H83065.St) :
    TM.steps trans n (TM.mirrorCfg ren c) = (TM.steps H83065.trans n c).map (TM.mirrorCfg ren) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [TM.steps, TM.step_mirrorCfg _ trans ren table]
    cases TM.step H83065.trans c with
    | none => rfl
    | some d => exact ih d

theorem runs_of_mirror {n : Nat} (h : ∃ c, TM.steps H83065.trans n (TM.blankCfg .D) = some c) :
    ∃ c, TM.steps trans n (TM.blankCfg .A) = some c := by
  obtain ⟨c, h⟩ := h
  exact ⟨_, by rw [show TM.blankCfg .A = TM.mirrorCfg ren (TM.blankCfg .D) from (TM.mirrorCfg_blank ren .D).symm, steps_mirror, h]; rfl⟩

end H131775

/-! ## The runs -/

/-- 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- does not halt in the first 10^100 steps from blank tape. -/
theorem H83065.far_run : ∃ c, TM.steps H83065.trans (10 ^ 100) (TM.blankCfg .A) = some c :=
  H83065.far (n := 10000) (K := 10 ^ 50) H83065.start_reach (by native_decide) (by decide +kernel)

/-- 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- does not halt in the first 10^100 steps from blank tape. -/
theorem H131775.far_run : ∃ c, TM.steps H131775.trans (10 ^ 100) (TM.blankCfg .A) = some c :=
  H131775.runs_of_mirror (H83065.far (n := 10000) (K := 10 ^ 50) H83065.startD_reach (by native_decide) (by decide +kernel))
