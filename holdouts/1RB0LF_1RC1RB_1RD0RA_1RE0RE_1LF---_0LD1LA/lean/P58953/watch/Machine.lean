import TM

/-!
# The watched partner

The table of 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF (bbchallenge id 58953, `H58953.trans` in
`P58953/Machine.lean`) with one more state, G, that watches the cell after `D> 0`:

* D on 0 writes 0 and moves right, as in the partner, but into G instead of E;
* G on 0 does what E does on 0 (`1LF`); G on 1 halts (the partner's E would do `1LA`).

So the watched partner runs the partner's run cell for cell (reading G as E), and halts exactly when the partner
stands in D with a 1 in one of the two cells ahead: D on 1 (where the partner halts too) or `D> 0 1` (where the
partner goes on, and 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA halts one step later).  Those are the breaks of
`TwinE.lean`.

The files next to this one (`py/port_watchE.py`) are the partner's own `Pascal.lean` ... `Start.lean`, unchanged
except for the namespace `H58953W`.  They check for this table because none of their lemmas passes D except on
`D> 0 0`, where G does what E does.
-/

namespace H58953W

open TM

inductive St where
  | A | B | C | D | E | F | G
  deriving DecidableEq, Repr

def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .E)
  | .B, false => some (true, .R, .C)
  | .B, true => some (true, .R, .B)
  | .C, false => some (true, .R, .D)
  | .C, true => some (false, .R, .A)
  | .D, false => some (false, .R, .G)
  | .D, true => none
  | .E, false => some (true, .L, .F)
  | .E, true => some (true, .L, .A)
  | .F, false => some (true, .L, .A)
  | .F, true => some (true, .L, .F)
  | .G, false => some (true, .L, .F)
  | .G, true => none

abbrev Config := TM.Cfg St
abbrev step := TM.step trans
abbrev steps := TM.steps trans
abbrev fstep := TM.fstep trans
abbrev fsteps := TM.fsteps trans
abbrev init : Config := TM.blankCfg .A
abbrev HaltsFromBlank : Prop := TM.Halts trans init

end H58953W
