import Core

/-!
# The nine machines

Written by `py/nine.py`.  Each table is the machine's text form; `core` proves that it contains the core of `Core.lean`
(for four of them after exchanging left and right), with the names of the states in the order `b c a f`.
-/

namespace Nine

open TM Core

/-- States A to F. -/
inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- Finds the number of steps in the detour rules. -/
macro "core_tac" : tactic => `(tactic| exact {
  b0 := rfl, b1 := rfl, c1 := rfl, a0 := rfl, a1 := rfl, f0 := rfl, f1 := rfl, g1 := rfl
  g0 := by first | exact ⟨1, by decide, fun _ _ => rfl⟩ | exact ⟨3, by decide, fun _ _ => rfl⟩
  c01 := by first | exact ⟨2, by decide, fun _ _ => rfl⟩ | exact ⟨3, by decide, fun _ _ => rfl⟩ | exact ⟨4, by decide, fun _ _ => rfl⟩ | exact ⟨5, by decide, fun _ _ => rfl⟩ | exact ⟨6, by decide, fun _ _ => rfl⟩ | exact ⟨7, by decide, fun _ _ => rfl⟩
  halt := by first | exact ⟨2, fun _ _ => ⟨_, rfl, rfl⟩⟩ | exact ⟨1, fun _ _ => ⟨_, rfl, rfl⟩⟩ | exact ⟨3, fun _ _ => ⟨_, rfl, rfl⟩⟩ | exact ⟨4, fun _ _ => ⟨_, rfl, rfl⟩⟩ | exact ⟨5, fun _ _ => ⟨_, rfl, rfl⟩⟩ })

/-- `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` -/
def H5380 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .D)
  | .B, false => some (true, .L, .C)
  | .B, true => none
  | .C, false => some (true, .R, .E)
  | .C, true => some (false, .L, .D)
  | .D, false => some (true, .L, .C)
  | .D, true => some (true, .L, .D)
  | .E, false => some (true, .R, .F)
  | .E, true => some (false, .R, .E)
  | .F, false => some (true, .R, .A)
  | .F, true => some (false, .R, .C)

theorem H5380_core : IsCore H5380 (fun | .b => St.E | .c => St.F | .a => St.C | .f => St.D) St.D := by core_tac

/-- `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` -/
def H144929 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => none
  | .B, false => some (true, .R, .C)
  | .B, true => some (true, .R, .B)
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .R, .B)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .L, .D)
  | .E, false => some (false, .L, .F)
  | .E, true => some (false, .L, .C)
  | .F, false => some (true, .L, .A)
  | .F, true => some (true, .R, .A)

theorem H144929_core : IsCore (mir H144929) (fun | .b => St.D | .c => St.E | .a => St.C | .f => St.B) St.B := by core_tac

/-- `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` -/
def H78071 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .C)
  | .B, false => some (true, .R, .C)
  | .B, true => none
  | .C, false => some (true, .L, .D)
  | .C, true => some (true, .L, .C)
  | .D, false => some (true, .R, .E)
  | .D, true => some (false, .L, .C)
  | .E, false => some (true, .R, .F)
  | .E, true => some (false, .R, .E)
  | .F, false => some (true, .R, .A)
  | .F, true => some (false, .R, .D)

theorem H78071_core : IsCore H78071 (fun | .b => St.E | .c => St.F | .a => St.D | .f => St.C) St.C := by core_tac

/-- `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` -/
def H25733 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .A)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .R, .A)
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .L, .C)
  | .D, false => some (false, .L, .E)
  | .D, true => some (false, .L, .B)
  | .E, false => some (true, .L, .F)
  | .E, true => some (true, .R, .F)
  | .F, false => some (true, .L, .A)
  | .F, true => none

theorem H25733_core : IsCore (mir H25733) (fun | .b => St.C | .c => St.D | .a => St.B | .f => St.A) St.A := by core_tac

/-- `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` -/
def H173888 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .D)
  | .B, false => some (true, .R, .C)
  | .B, true => some (true, .L, .E)
  | .C, false => some (true, .L, .D)
  | .C, true => none
  | .D, false => some (true, .R, .F)
  | .D, true => some (false, .L, .E)
  | .E, false => some (true, .L, .D)
  | .E, true => some (true, .L, .E)
  | .F, false => some (true, .R, .A)
  | .F, true => some (false, .R, .F)

theorem H173888_core : IsCore H173888 (fun | .b => St.F | .c => St.A | .a => St.D | .f => St.E) St.E := by core_tac

/-- `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` -/
def H129932 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .F)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .R, .B)
  | .C, false => some (false, .R, .D)
  | .C, true => some (false, .R, .A)
  | .D, false => some (true, .R, .E)
  | .D, true => some (true, .L, .E)
  | .E, false => some (true, .R, .F)
  | .E, true => none
  | .F, false => some (true, .L, .A)
  | .F, true => some (true, .L, .F)

theorem H129932_core : IsCore H129932 (fun | .b => St.B | .c => St.C | .a => St.A | .f => St.F) St.F := by core_tac

/-- `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` -/
def H51276 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .F)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .R, .B)
  | .C, false => some (false, .R, .D)
  | .C, true => some (false, .R, .A)
  | .D, false => some (true, .R, .E)
  | .D, true => some (false, .L, .D)
  | .E, false => some (true, .L, .F)
  | .E, true => none
  | .F, false => some (true, .L, .A)
  | .F, true => some (true, .L, .F)

theorem H51276_core : IsCore H51276 (fun | .b => St.B | .c => St.C | .a => St.A | .f => St.F) St.F := by core_tac

/-- `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` -/
def H111043 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .A)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .R, .F)
  | .C, false => some (true, .R, .D)
  | .C, true => some (true, .L, .E)
  | .D, false => some (true, .R, .E)
  | .D, true => none
  | .E, false => some (true, .L, .F)
  | .E, true => some (true, .L, .E)
  | .F, false => some (true, .R, .A)
  | .F, true => some (false, .L, .E)

theorem H111043_core : IsCore H111043 (fun | .b => St.A | .c => St.B | .a => St.F | .f => St.E) St.E := by core_tac

/-- `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` -/
def H28668 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .A)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .R, .F)
  | .C, false => some (false, .R, .D)
  | .C, true => some (true, .L, .E)
  | .D, false => some (false, .L, .E)
  | .D, true => none
  | .E, false => some (true, .L, .F)
  | .E, true => some (true, .L, .E)
  | .F, false => some (true, .R, .A)
  | .F, true => some (false, .L, .C)

theorem H28668_core : IsCore H28668 (fun | .b => St.A | .c => St.B | .a => St.F | .f => St.E) St.C := by core_tac

end Nine
