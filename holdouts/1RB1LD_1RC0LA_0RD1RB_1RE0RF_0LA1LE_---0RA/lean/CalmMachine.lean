import TM

/-!
# The table of 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA, stopped at the events of `StepPairs.lean`

The same moves as the table of `Machine.lean`, with four more states that are D, E, F and A just after C has read a 0.
They remember that 0, so the machine can halt as soon as the cells after it are neither `0 0` nor `1 1 0`, which is
where one of the three events of `StepPairs.lean` stands on the tape.  `CalmPair.lean` proves what this gives.

`mkcalm.sh` writes the engines for this table: `Rules.lean`, `Levels.lean`, `Macro.lean`, `Calls.lean`, `Engine.lean`,
`Fast.lean` and `Far.lean` with the name of the table changed and nothing else.  That their proofs go through says that no run rule
of the engine passes an event.
-/

namespace Calm

open TM

inductive St where
  | A | B | C | D | E | F
  /-- After C on 0. -/
  | D'
  /-- After C on 0 0. -/
  | E'
  /-- After C on 0 1. -/
  | F'
  /-- After C on 0 1 1. -/
  | A'
  deriving DecidableEq, Repr

def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .D)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .L, .A)
  | .C, false => some (false, .R, .D')
  | .C, true => some (true, .R, .B)
  | .D, false => some (true, .R, .E)
  | .D, true => some (false, .R, .F)
  | .E, false => some (false, .L, .A)
  | .E, true => some (true, .L, .E)
  | .F, false => none
  | .F, true => some (false, .R, .A)
  | .D', false => some (true, .R, .E')
  | .D', true => some (false, .R, .F')
  | .E', false => some (false, .L, .A)
  | .E', true => none
  | .F', false => none
  | .F', true => some (false, .R, .A')
  | .A', false => some (true, .R, .B)
  | .A', true => none

abbrev Config := TM.Cfg St
abbrev step := TM.step trans
abbrev steps := TM.steps trans
abbrev init : Config := TM.blankCfg .A
abbrev HaltsFromBlank : Prop := TM.Halts trans init

end Calm
