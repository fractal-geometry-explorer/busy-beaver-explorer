import TM

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---

The mirror image of the BB(6) holdout 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- (bbchallenge id 55410), its states renamed
(C, A, B, E, D, F as A, B, C, D, E, F). `MirrorStage.lean` ties its runs to the machine's own.

Copied from the sibling 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE--- with the table changed.  Halting transitions: F1.
-/

namespace H55410M

open TM

/-- The states. -/
inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- The transition table of 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---: (write, move, next state); `none` halts. -/
def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .E)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .R, .E)
  | .C, false => some (false, .R, .A)
  | .C, true => some (false, .L, .D)
  | .D, false => some (true, .L, .A)
  | .D, true => some (true, .R, .B)
  | .E, false => some (false, .L, .C)
  | .E, true => some (false, .R, .F)
  | .F, false => some (false, .L, .C)
  | .F, true => none

/-- The machine's text form, as the table above was generated from. -/
def text : String := "1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---"

abbrev Config := TM.Cfg St
abbrev step := TM.step trans
abbrev steps := TM.steps trans
abbrev fstep := TM.fstep trans
abbrev fsteps := TM.fsteps trans
/-- The configuration of the run from blank tape. -/
abbrev init : Config := TM.blankCfg .A
/-- The machine halts from blank tape. -/
abbrev HaltsFromBlank : Prop := TM.Halts trans init

end H55410M
