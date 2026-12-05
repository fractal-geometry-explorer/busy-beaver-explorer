import Machine

/-! # 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC: proved rules

Shift rules (the head crossing a run of copies of a word in one go) found in the run and proved for every count and every tape around them by `tools/py/bbtools/symtm.py` (the folder's `py/rules.py` rewrites this file). -/

namespace H28668

open TM

/-- Shift rule: in state F the head crosses n copies of 10 leftward, 4 steps per copy, leaving 10 behind (the word 1 next to the head travels along). -/
theorem shift_l_F_10 (n : Nat) (L R : Tape) :
    steps (4 * n) ⟨rep (n) [false, true] (L), cons true (R), .F⟩ = some ⟨L, cons true (rep (n) [true, false] (R)), .F⟩ := by
  have c0 : ∀ L R : Tape, steps 4 ⟨app [false, true] L, app [true] R, .F⟩ = some ⟨L, app [true] (app [true, false] R), .F⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 4) ⟨rep (n) [false, true] (L), cons true (R), .F⟩ = some ⟨L, cons true (rep (n) [true, false] (R)), .F⟩ :=
    cross_l trans c0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 4) (by omega) (h0)

/-- Shift rule: in state E the head crosses n copies of 01 leftward, 4 steps per copy, leaving 01 behind (the word 0 next to the head travels along). -/
theorem shift_l_E_01 (n : Nat) (L R : Tape) :
    steps (4 * n) ⟨rep (n) [true, false] (L), cons false (R), .E⟩ = some ⟨L, cons false (rep (n) [false, true] (R)), .E⟩ := by
  have c0 : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true] R), .E⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 4) ⟨rep (n) [true, false] (L), cons false (R), .E⟩ = some ⟨L, cons false (rep (n) [false, true] (R)), .E⟩ :=
    cross_l trans c0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 4) (by omega) (h0)

/-- Shift rule: in state C the head crosses n copies of 01 leftward, 4 steps per copy, leaving 10 behind (the word 00 next to the head travels along). -/
theorem shift_l_C_01 (n : Nat) (L R : Tape) :
    steps (4 * n) ⟨rep (n) [true, false] (L), cons false (cons false (R)), .C⟩ = some ⟨L, cons false (cons false (rep (n) [true, false] (R))), .C⟩ := by
  have c0 : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [false, false] R, .C⟩ = some ⟨L, app [false, false] (app [true, false] R), .C⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 4) ⟨rep (n) [true, false] (L), cons false (cons false (R)), .C⟩ = some ⟨L, cons false (cons false (rep (n) [true, false] (R))), .C⟩ :=
    cross_l trans c0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 4) (by omega) (h0)

/-- Shift rule: in state A the head crosses n copies of 0101 rightward, 4 steps per copy, leaving 1010 behind. -/
theorem shift_r_A_0101 (n : Nat) (L R : Tape) :
    steps (4 * n) ⟨L, rep (n) [false, true, false, true] (R), .A⟩ = some ⟨rep (n) [false, true, false, true] (L), R, .A⟩ := by
  have c0 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true, false, true] R, .A⟩ = some ⟨app [] (app [false, true, false, true] L), R, .A⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 4) ⟨L, rep (n) [false, true, false, true] (R), .A⟩ = some ⟨rep (n) [false, true, false, true] (L), R, .A⟩ :=
    cross_r trans c0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 4) (by omega) (h0)

/-- Shift rule: in state F the head crosses n copies of 0101 rightward, 4 steps per copy, leaving 1010 behind. -/
theorem shift_r_F_0101 (n : Nat) (L R : Tape) :
    steps (4 * n) ⟨L, rep (n) [false, true, false, true] (R), .F⟩ = some ⟨rep (n) [false, true, false, true] (L), R, .F⟩ := by
  have c0 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true, false, true] R, .F⟩ = some ⟨app [] (app [false, true, false, true] L), R, .F⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 4) ⟨L, rep (n) [false, true, false, true] (R), .F⟩ = some ⟨rep (n) [false, true, false, true] (L), R, .F⟩ :=
    cross_r trans c0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 4) (by omega) (h0)

/-- Shift rule: in state B the head crosses n copies of 1010 rightward, 4 steps per copy, leaving 0101 behind. -/
theorem shift_r_B_1010 (n : Nat) (L R : Tape) :
    steps (4 * n) ⟨L, rep (n) [true, false, true, false] (R), .B⟩ = some ⟨rep (n) [true, false, true, false] (L), R, .B⟩ := by
  have c0 : ∀ L R : Tape, steps 4 ⟨app [] L, app [true, false, true, false] R, .B⟩ = some ⟨app [] (app [true, false, true, false] L), R, .B⟩ := fun _ _ => rfl
  have h0 : steps ((n) * 4) ⟨L, rep (n) [true, false, true, false] (R), .B⟩ = some ⟨rep (n) [true, false, true, false] (L), R, .B⟩ :=
    cross_r trans c0 (n) (L) (R)
  exact steps_congr trans (a := (n) * 4) (by omega) (h0)

/-- One copy of 01 crossed rightward in state A turns the head into state F (and F back into A): the rightward sweep leaves a block (01)^n in A or F according to the parity of n. -/
theorem parity_A_01 (L R : Tape) :
    steps (2) ⟨L, cons false (cons true (R)), .A⟩ = some ⟨cons false (cons true (L)), R, .F⟩ := by
  have hn : 2 = 2 := by omega
  have h0 : steps 2 ⟨L, cons false (cons true (R)), .A⟩ = some ⟨cons false (cons true (L)), R, .F⟩ := rfl
  exact steps_congr trans hn (h0)

/-- One copy of 01 crossed rightward in state F: back to state A. -/
theorem parity_F_01 (L R : Tape) :
    steps (2) ⟨L, cons false (cons true (R)), .F⟩ = some ⟨cons false (cons true (L)), R, .A⟩ := by
  have hn : 2 = 2 := by omega
  have h0 : steps 2 ⟨L, cons false (cons true (R)), .F⟩ = some ⟨cons false (cons true (L)), R, .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Entering a run of exactly three 0s from the left in state A leads to D reading 1, the halting transition. -/
theorem halt_A_wall3 (L R : Tape) :
    steps (3) ⟨L, cons false (cons false (cons false (cons true (R)))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons true (R), .D⟩ := by
  have hn : 3 = 3 := by omega
  have h0 : steps 3 ⟨L, cons false (cons false (cons false (cons true (R)))), .A⟩ = some ⟨cons false (cons true (cons true (L))), cons true (R), .D⟩ := rfl
  exact steps_congr trans hn (h0)

end H28668
