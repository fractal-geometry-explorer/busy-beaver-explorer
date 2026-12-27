import ZeroRun

/-!
# No halt in the first `10^20000` steps, for all three machines of this table

The runs of `ZeroRun.lean` from states A, C and E, each about 2.1 million ticks.  Not in `check.sh`: run `check_long.sh` (compiled code, about 3
minutes, 5 GB of memory).

The holdouts 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB and 1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE are this table read in a mirror with
its states renamed, started in state C and in state E, so their runs from blank tape are the other two runs step by step (`mirror_run`).
-/

set_option autoImplicit false

namespace H10442

open TM

theorem long_run_A : ∃ c, steps (2 ^ 66439) init = some c := ((Outer.start at_A).ticks 2095000).steps_of (by native_decide)
theorem long_run_C : ∃ c, steps (2 ^ 66439) (blankCfg .C : Config) = some c := ((Outer.start at_C).ticks 2091000).steps_of (by native_decide)
theorem long_run_E : ∃ c, steps (2 ^ 66439) (blankCfg .E : Config) = some c := ((Outer.start at_E).ticks 2087000).steps_of (by native_decide)

/-! ## The two machines in the mirror -/

theorem mirror_run {δ : St → Bool → Option (Bool × Dir × St)} {φ : St → St}
    (h : ∀ q b, δ (φ q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, φ t.2.2))) {q : St} {n : Nat}
    (hr : ∃ c, steps n (blankCfg q) = some c) : ∃ c, TM.steps δ n (blankCfg (φ q)) = some c := by
  have key : ∀ (n : Nat) (c : Config), TM.steps δ n (mirrorCfg φ c) = (steps n c).map (mirrorCfg φ) := by
    intro n
    induction n with
    | zero => exact fun c => rfl
    | succ n ih =>
      intro c
      rw [steps, TM.steps, TM.steps, step_mirrorCfg trans δ φ h c]
      cases TM.step trans c with
      | none => rfl
      | some c' => exact ih c'
  obtain ⟨c, hr⟩ := hr
  exact ⟨mirrorCfg φ c, by rw [← mirrorCfg_blank, key, hr]; rfl⟩

/-- The table of 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB. -/
def transC : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .E)
  | .B, false => some (false, .R, .C)
  | .B, true => none
  | .C, false => some (true, .R, .D)
  | .C, true => some (false, .R, .D)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .L, .F)
  | .E, false => some (true, .R, .A)
  | .E, true => some (false, .L, .D)
  | .F, false => some (true, .L, .C)
  | .F, true => some (true, .R, .B)

/-- The table of 1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE. -/
def transE : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .B)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .L, .F)
  | .C, false => some (true, .R, .D)
  | .C, true => some (false, .L, .B)
  | .D, false => some (true, .R, .E)
  | .D, true => some (true, .R, .C)
  | .E, false => some (false, .R, .A)
  | .E, true => none
  | .F, false => some (true, .L, .A)
  | .F, true => some (true, .R, .E)

/-- States of this machine to states of the two others. -/
def φC : St → St
  | .A => .D
  | .B => .E
  | .C => .A
  | .D => .B
  | .E => .C
  | .F => .F

def φE : St → St
  | .A => .B
  | .B => .C
  | .C => .D
  | .D => .E
  | .E => .A
  | .F => .F

theorem mirrorC (q : St) (b : Bool) : transC (φC q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, φC t.2.2)) := by
  cases q <;> cases b <;> rfl

theorem mirrorE (q : St) (b : Bool) : transE (φE q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, φE t.2.2)) := by
  cases q <;> cases b <;> rfl

set_option exponentiation.threshold 70000 in
/-- **1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB does not halt in its first `10^20000` steps from blank tape.** -/
theorem long_run_mirrorC : ∃ c, TM.steps transC (2 ^ 66439) (blankCfg .A) = some c :=
  mirror_run (q := .C) (n := 2 ^ 66439) mirrorC long_run_C

set_option exponentiation.threshold 70000 in
/-- **1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE does not halt in its first `10^20000` steps from blank tape.** -/
theorem long_run_mirrorE : ∃ c, TM.steps transE (2 ^ 66439) (blankCfg .A) = some c :=
  mirror_run (q := .E) (n := 2 ^ 66439) mirrorE long_run_E

theorem ten : 10 ^ 20000 ≤ 2 ^ 66439 := by decide +kernel

end H10442

#print axioms H10442.long_run_A
#print axioms H10442.long_run_mirrorC
#print axioms H10442.long_run_mirrorE
