import TM

/-!
# One table under four holdouts

`trans` is the table of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA with one more place to stop: after `A` reads a 1, the machine is
in state `G` instead of `F`.  `G` does what `F` does on a 0 and stops on a 1.  The group rules of this folder (`Groups`, `Pass`,
`Counter`, `FarEnd`, `XPass`, …) are proved for this table.  A run of it is a run of each of the four holdouts of
`Link.lean`, so all of them hold for the four.
-/

namespace U89727

open TM

/-- The states. -/
inductive St where
  | A | B | C | D | E | F | G
  deriving DecidableEq, Repr

/-- (write, move, next state); `none` stops. -/
def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .G)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .L, .F)
  | .C, false => some (true, .R, .D)
  | .C, true => some (false, .L, .B)
  | .D, false => some (false, .R, .A)
  | .D, true => some (true, .R, .E)
  | .E, false => some (true, .R, .D)
  | .E, true => none
  | .F, false => some (false, .R, .C)
  | .F, true => some (false, .L, .A)
  | .G, false => some (false, .R, .C)
  | .G, true => none

abbrev Config := TM.Cfg St
abbrev step := TM.step trans
abbrev steps := TM.steps trans

end U89727
