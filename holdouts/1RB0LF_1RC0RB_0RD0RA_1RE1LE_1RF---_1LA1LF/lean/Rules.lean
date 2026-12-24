import Machine

/-! # 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF: proved rules

Shift rules (the head crossing a run of copies of a word in one go) found in the run and proved for every count and every tape around them by `tools/py/bbtools/symtm.py` (the folder's `py/rules.py` rewrites this file). -/

namespace H129932

open TM

/-- Shift rule: in state A the head crosses n copies of 10 leftward, 2 steps per copy, leaving 10 behind (the word 1 next to the head travels along). -/
theorem shift_l_A_10 (n : Nat) (L R : Tape) :
    steps (2 * n) ⟨rep (n) [false, true] (L), cons true (R), .A⟩ = some ⟨L, cons true (rep (n) [true, false] (R)), .A⟩ := by
  have c0 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [false, true] L, (cons true (R)), .A⟩ = some ⟨L, (cons true (rep n [true, false] R)), .A⟩ := fun n => cross_l trans c0 n
  have h0 : steps ((n) * 2) ⟨rep (n) [false, true] (L), cons true (R), .A⟩ = some ⟨L, cons true (rep (n) [true, false] (R)), .A⟩ :=
    g0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 2) (by omega) (h0)

/-- Shift rule: in state F the head crosses n copies of 01 leftward, 2 steps per copy, leaving 01 behind (the word 0 next to the head travels along). -/
theorem shift_l_F_01 (n : Nat) (L R : Tape) :
    steps (2 * n) ⟨rep (n) [true, false] (L), cons false (R), .F⟩ = some ⟨L, cons false (rep (n) [false, true] (R)), .F⟩ := by
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .F⟩ = some ⟨L, app [false] (app [false, true] R), .F⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨rep n [true, false] L, (cons false (R)), .F⟩ = some ⟨L, (cons false (rep n [false, true] R)), .F⟩ := fun n => cross_l trans c0 n
  have h0 : steps ((n) * 2) ⟨rep (n) [true, false] (L), cons false (R), .F⟩ = some ⟨L, cons false (rep (n) [false, true] (R)), .F⟩ :=
    g0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 2) (by omega) (h0)

/-- Shift rule: in state B the head crosses n copies of 1010 rightward, 4 steps per copy, leaving 0101 behind. -/
theorem shift_r_B_1010 (n : Nat) (L R : Tape) :
    steps (4 * n) ⟨L, rep (n) [true, false, true, false] (R), .B⟩ = some ⟨rep (n) [true, false, true, false] (L), R, .B⟩ := by
  have c0 : ∀ L R : Tape, steps 4 ⟨app [] L, app [true, false, true, false] R, .B⟩ = some ⟨app [] (app [true, false, true, false] L), R, .B⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [true, false, true, false] R, .B⟩ = some ⟨(rep n [true, false, true, false] L), R, .B⟩ := fun n => cross_r trans c0 n
  have h0 : steps ((n) * 4) ⟨L, rep (n) [true, false, true, false] (R), .B⟩ = some ⟨rep (n) [true, false, true, false] (L), R, .B⟩ :=
    g0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 4) (by omega) (h0)

/-- Shift rule: in state C the head crosses n copies of 1010 rightward, 4 steps per copy, leaving 0101 behind. -/
theorem shift_r_C_1010 (n : Nat) (L R : Tape) :
    steps (4 * n) ⟨L, rep (n) [true, false, true, false] (R), .C⟩ = some ⟨rep (n) [true, false, true, false] (L), R, .C⟩ := by
  have c0 : ∀ L R : Tape, steps 4 ⟨app [] L, app [true, false, true, false] R, .C⟩ = some ⟨app [] (app [true, false, true, false] L), R, .C⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [true, false, true, false] R, .C⟩ = some ⟨(rep n [true, false, true, false] L), R, .C⟩ := fun n => cross_r trans c0 n
  have h0 : steps ((n) * 4) ⟨L, rep (n) [true, false, true, false] (R), .C⟩ = some ⟨rep (n) [true, false, true, false] (L), R, .C⟩ :=
    g0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 4) (by omega) (h0)

/-- Shift rule: in state A the head crosses n copies of 0101 rightward, 4 steps per copy, leaving 1010 behind. -/
theorem shift_r_A_0101 (n : Nat) (L R : Tape) :
    steps (4 * n) ⟨L, rep (n) [false, true, false, true] (R), .A⟩ = some ⟨rep (n) [false, true, false, true] (L), R, .A⟩ := by
  have c0 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true, false, true] R, .A⟩ = some ⟨app [] (app [false, true, false, true] L), R, .A⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [false, true, false, true] R, .A⟩ = some ⟨(rep n [false, true, false, true] L), R, .A⟩ := fun n => cross_r trans c0 n
  have h0 : steps ((n) * 4) ⟨L, rep (n) [false, true, false, true] (R), .A⟩ = some ⟨rep (n) [false, true, false, true] (L), R, .A⟩ :=
    g0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 4) (by omega) (h0)

/-- Shift rule: in state B the head crosses n copies of 0101 rightward, 4 steps per copy, leaving 1010 behind. -/
theorem shift_r_B_0101 (n : Nat) (L R : Tape) :
    steps (4 * n) ⟨L, rep (n) [false, true, false, true] (R), .B⟩ = some ⟨rep (n) [false, true, false, true] (L), R, .B⟩ := by
  have c0 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true, false, true] R, .B⟩ = some ⟨app [] (app [false, true, false, true] L), R, .B⟩ := fun _ _ => rfl
  have g0 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [false, true, false, true] R, .B⟩ = some ⟨(rep n [false, true, false, true] L), R, .B⟩ := fun n => cross_r trans c0 n
  have h0 : steps ((n) * 4) ⟨L, rep (n) [false, true, false, true] (R), .B⟩ = some ⟨rep (n) [false, true, false, true] (L), R, .B⟩ :=
    g0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 4) (by omega) (h0)

/-- One copy of 10 crossed rightward in state B turns the head into state C (and C back into B): the rightward sweep leaves a block (10)^n in B or C according to the parity of n. -/
theorem parity_B_10 (L R : Tape) :
    steps (2) ⟨L, cons true (cons false (R)), .B⟩ = some ⟨cons true (cons false (L)), R, .C⟩ := by
  have hn : 2 = 2 := by omega
  have h0 : steps 2 ⟨L, cons true (cons false (R)), .B⟩ = some ⟨cons true (cons false (L)), R, .C⟩ := rfl
  exact steps_congr trans hn (h0)

/-- One copy of 10 crossed rightward in state C: back to state B. -/
theorem parity_C_10 (L R : Tape) :
    steps (2) ⟨L, cons true (cons false (R)), .C⟩ = some ⟨cons true (cons false (L)), R, .B⟩ := by
  have hn : 2 = 2 := by omega
  have h0 : steps 2 ⟨L, cons true (cons false (R)), .C⟩ = some ⟨cons true (cons false (L)), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Entering a run of exactly three 0s from the left in state B leads to E reading 1, the halting transition. -/
theorem halt_B_wall3 (L R : Tape) :
    steps (4) ⟨L, cons true (cons false (cons false (cons false (cons true (R))))), .B⟩ = some ⟨cons true (cons false (cons true (cons false (L)))), cons true (R), .E⟩ := by
  have hn : 4 = 4 := by omega
  have h0 : steps 4 ⟨L, cons true (cons false (cons false (cons false (cons true (R))))), .B⟩ = some ⟨cons true (cons false (cons true (cons false (L)))), cons true (R), .E⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Entering a run of exactly four 0s from the left in state A leads to E reading 1, the halting transition. -/
theorem halt_A_wall4 (L R : Tape) :
    steps (4) ⟨L, cons false (cons false (cons false (cons false (cons true (R))))), .A⟩ = some ⟨cons true (cons false (cons true (cons true (L)))), cons true (R), .E⟩ := by
  have hn : 4 = 4 := by omega
  have h0 : steps 4 ⟨L, cons false (cons false (cons false (cons false (cons true (R))))), .A⟩ = some ⟨cons true (cons false (cons true (cons true (L)))), cons true (R), .E⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Halt chain, visit 1: B meets 0 0 1 0 0 (two 00 defects one pair apart), turns back and leaves 1 1 1 0 0. -/
theorem chain1_make_111_00 (L R : Tape) :
    steps (4) ⟨L, cons false (cons false (cons true (cons false (cons false (R))))), .B⟩ = some ⟨cons true (cons true (L)), cons true (cons false (cons false (R))), .F⟩ := by
  have hn : 4 = 4 := by omega
  have h0 : steps 4 ⟨L, cons false (cons false (cons true (cons false (cons false (R))))), .B⟩ = some ⟨cons true (cons true (L)), cons true (cons false (cons false (R))), .F⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Halt chain, visit 2: if the sweep now reaches the run of 1s in state A (B two cells earlier), it turns at its second 1 and leaves 0 1 1 0 0 after the next step. -/
theorem chain2_A_turns_at_111 (L R : Tape) :
    steps (4) ⟨L, cons false (cons true (cons true (cons true (cons true (cons false (cons false (R))))))), .B⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))), .A⟩ := by
  have hn : 4 = 4 := by omega
  have h0 : steps 4 ⟨L, cons false (cons true (cons true (cons true (cons true (cons false (cons false (R))))))), .B⟩ = some ⟨L, cons true (cons true (cons false (cons true (cons true (cons false (cons false (R))))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Halt chain, visit 3: if the sweep reaches 0 1 1 0 0 in state B, A turns at the second 1 and leaves a run of three 0s with the head on its left. -/
theorem chain3_wall_left_of_head (L R : Tape) :
    steps (4) ⟨L, cons false (cons true (cons true (cons false (cons false (R))))), .B⟩ = some ⟨L, cons true (cons true (cons false (cons false (cons false (R))))), .A⟩ := by
  have hn : 4 = 4 := by omega
  have h0 : steps 4 ⟨L, cons false (cons true (cons true (cons false (cons false (R))))), .B⟩ = some ⟨L, cons true (cons true (cons false (cons false (cons false (R))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Halt chain, visit 4: if the sweep reaches 0 1 0 0 0 1 in state A, the machine reaches E on a 1, the halting transition. -/
theorem chain4_halt (L R : Tape) :
    steps (5) ⟨L, cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .A⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (L))))), cons true (R), .E⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨L, cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .A⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (L))))), cons true (R), .E⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Halt chain, visit 4, the other parity: reaching 0 1 0 0 0 1 in state B turns back at the end of the wall. -/
theorem chain4_safe (L R : Tape) :
    steps (6) ⟨L, cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .B⟩ = some ⟨cons true (cons true (cons false (cons true (L)))), cons false (cons true (R)), .E⟩ := by
  have hn : 6 = 6 := by omega
  have h0 : steps 6 ⟨L, cons false (cons true (cons false (cons false (cons false (cons true (R)))))), .B⟩ = some ⟨cons true (cons true (cons false (cons true (L)))), cons false (cons true (R)), .E⟩ := rfl
  exact steps_congr trans hn (h0)

end H129932
