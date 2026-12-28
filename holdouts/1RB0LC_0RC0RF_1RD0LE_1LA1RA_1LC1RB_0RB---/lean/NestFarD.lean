import RoundD
import StartForm
import Mirror

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---, the run from state D: no halt in the first 10^1020 steps

After 233,971 steps from blank tape in state D the machine is at the start form `startD 72 W` (`start_atD`), where W is
the counter `(0010)^43 0011`.  From there `nestRun` (`NestRun.lean`) makes 1,942 rounds (`RoundD.lean`).  Both are
evaluated by `native_decide` with compiled code loaded, in a few seconds (`check_far_d.sh`, not part of `check.sh`).

`H149506.no_halt_far` is the same for the partner 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC, whose run from blank tape
is this run in the mirror (`Mirror.lean`).
-/

namespace H104920

open TM

/-- The start form after 233,971 steps as lists, up to blank cells at both ends. -/
def startDL : List Bool := [true, false, true, true] ++ reps 72 [false, true, true, true] []
def startDR : List Bool := [false, false, true, true, true, false] ++ reps 43 w [false, false, true, true]

theorem start_runD : (fsteps 233971 (FCfg.blank .D)).any
    (fun c => sameTape c.l startDL && sameTape c.r startDR && decide (c.st = .B)) = true := by
  native_decide

/-- The run from blank tape in state D is at a start form after 233,971 steps. -/
theorem start_atD : steps 233971 (blankCfg .D) = some (startD (2 * 32 + 8) (eT 43 2)) := by
  have h := start_runD
  cases e : fsteps 233971 (FCfg.blank .D) with
  | none => rw [e] at h; simp at h
  | some c =>
    rw [e] at h
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine (blank_reaches trans e).trans ?_
    unfold FCfg.toCfg
    rw [sameTape_app h1, sameTape_app h2, h3, startDL, startDR, ← app_app, ← app_app, app_reps, app_reps]
    rfl

/-- A bound that `nestRun` gives for the rounds from there holds for the run from blank tape in state D. -/
theorem no_halt_ofD {N e r : Nat} (h : (nestRun e (rounds 32 r) 43 2 0).any (fun b => decide (N ≤ b)) = true) :
    ∃ c, steps N (blankCfg .D) = some c := by
  cases e' : nestRun e (rounds 32 r) 43 2 0 with
  | none => rw [e'] at h; cases h
  | some b =>
    rw [e'] at h
    simp only [Option.any_some, decide_eq_true_eq] at h
    obtain ⟨m, c, hm, hs⟩ := far_soundD (by omega) e'
    obtain ⟨d, hd⟩ := Nat.le.dest (show N ≤ 233971 + m by omega)
    exact steps_le trans (hd ▸ steps_seq trans start_atD hs)

theorem far_runD : (nestRun 1000000 (rounds 32 1942) 43 2 0).any (fun b => decide (10 ^ 1020 ≤ b)) = true := by
  native_decide

/-- No halt in the first 10^1020 steps from state D. -/
theorem no_halt_farD : ∃ c, steps (10 ^ 1020) (blankCfg .D) = some c := no_halt_ofD far_runD

/-- Steps of the partner's machine are steps here, in the mirror. -/
theorem steps_mirrorφ (n : Nat) (c : H149506.Config) :
    steps n (mirrorCfg φ c) = (H149506.steps n c).map (mirrorCfg φ) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [steps, H149506.steps, TM.steps, step_mirrorCfg H149506.trans trans φ is_mirror c]
    cases TM.step H149506.trans c with
    | none => rfl
    | some d => exact ih d

end H104920

namespace H149506

open TM

/-- **1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC does not halt in its first 10^1020 steps.** -/
theorem no_halt_far : ∃ c, steps (10 ^ 1020) init = some c := by
  obtain ⟨c, h⟩ := H104920.no_halt_farD
  have e : blankCfg H104920.St.D = mirrorCfg H104920.φ init := (mirrorCfg_blank H104920.φ .A).symm
  rw [e, H104920.steps_mirrorφ] at h
  cases h' : steps (10 ^ 1020) init with
  | none => rw [h'] at h; cases h
  | some d => exact ⟨d, rfl⟩

end H149506
