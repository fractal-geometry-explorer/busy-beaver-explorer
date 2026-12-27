import GroupSound
import TM.SameTable

/-! # Three machines with one table: no halt in the first 10^200 steps

1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---, started in B, is 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---; started in C, seen in
a mirror, it is 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---.  So the program of `GroupRun.lean` runs all three.
Evaluated by `native_decide`; `GroupFarA.lean`, `GroupFarB.lean` and `GroupFarC.lean` go to 10^5000 steps. -/

namespace H162730

open TM

/-- The table of 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---. -/
def transB : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .C)
  | .B, false => some (true, .L, .A)
  | .B, true => some (false, .R, .E)
  | .C, false => some (false, .L, .D)
  | .C, true => some (false, .L, .B)
  | .D, false => some (true, .R, .A)
  | .D, true => some (true, .L, .D)
  | .E, false => some (false, .R, .C)
  | .E, true => some (true, .R, .F)
  | .F, false => some (false, .R, .A)
  | .F, true => none

/-- The table of 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---. -/
def transC : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .C)
  | .B, false => some (true, .L, .A)
  | .B, true => some (false, .R, .D)
  | .C, false => some (false, .L, .D)
  | .C, true => some (true, .L, .F)
  | .D, false => some (false, .R, .E)
  | .D, true => some (false, .R, .A)
  | .E, false => some (true, .L, .B)
  | .E, true => some (true, .R, .E)
  | .F, false => some (false, .L, .B)
  | .F, true => none

def toB : St → St
  | .A => .D | .B => .A | .C => .B | .D => .C | .E => .E | .F => .F

def toC : St → St
  | .A => .E | .B => .B | .C => .A | .D => .D | .E => .C | .F => .F

/-- Machines that move in step take equally many steps. -/
theorem steps_map (δ' : St → Bool → Option (Bool × Dir × St)) (f : Config → Config)
    (h : ∀ c, TM.step δ' (f c) = (TM.step trans c).map f) :
    ∀ (n : Nat) {c d : Config}, steps n c = some d → TM.steps δ' n (f c) = some (f d)
  | 0, c, d, e => by cases e; rfl
  | n + 1, c, d, e => by
    cases hs : TM.step trans c with
    | none => simp [steps, TM.steps, hs] at e
    | some c' =>
      rw [steps, steps_succ_of_step trans n hs] at e
      rw [steps_succ_of_step δ' n (by rw [h c, hs]; rfl)]
      exact steps_map δ' f h n e

theorem stepsB {n : Nat} (h : ∃ c, steps n (blankCfg .B) = some c) : ∃ c, TM.steps transB n (blankCfg .A) = some c := by
  obtain ⟨c, h⟩ := h
  exact ⟨_, steps_map transB (renameCfg toB) (step_renameCfg trans transB toB (by intro q b; cases q <;> cases b <;> rfl)) n h⟩

theorem stepsC {n : Nat} (h : ∃ c, steps n (blankCfg .C) = some c) : ∃ c, TM.steps transC n (blankCfg .A) = some c := by
  obtain ⟨c, h⟩ := h
  have h := steps_map transC (mirrorCfg toC) (step_mirrorCfg trans transC toC (by intro q b; cases q <;> cases b <;> rfl)) n h
  rw [mirrorCfg_blank] at h
  exact ⟨_, h⟩

/-- The bound as a power of ten. -/
theorem no_halt_pow {q : St} {e n : Nat} (h : runs q (10 ^ e) n = true) :
    ∃ c, steps (10 ^ (e + e)) (blankCfg q) = some c := by
  obtain ⟨c, h⟩ := no_halt h
  rw [← Nat.pow_add, show 24 * 10 ^ (e + e) = 10 ^ (e + e) + 23 * 10 ^ (e + e) by omega] at h
  exact steps_prefix _ _ h

theorem A_200 : ∃ c, steps (10 ^ 200) init = some c := no_halt_pow (e := 100) (n := 10 ^ 12) (by native_decide)
theorem B_200 : ∃ c, TM.steps transB (10 ^ 200) (blankCfg .A) = some c :=
  stepsB (no_halt_pow (e := 100) (n := 10 ^ 12) (by native_decide))
theorem C_200 : ∃ c, TM.steps transC (10 ^ 200) (blankCfg .A) = some c :=
  stepsC (no_halt_pow (e := 100) (n := 10 ^ 12) (by native_decide))

end H162730

#print axioms H162730.no_halt
#print axioms H162730.C_200
