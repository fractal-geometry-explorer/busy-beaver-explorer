import Twin

/-!
# The lockstep product of the twins

`1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` (this machine) and `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD` (the twin)
run as one machine whose states are the seven paired states of `Twin.lean`, this machine's state first:

    AA  BB  CC  CF  DD  EC  FE

Where the paired states act alike, the product acts as both; at the three breaks it halts:

* `CC` reading 1 (the two machines write or move differently),
* `CF` reading 0 (the twin halts),
* `EC` reading 0 (this machine halts).

As a machine text, with AA..FE renamed A..G: `1RB1LE_1RC1RG_1LA---_---1RE_1RF0LB_---0RA_0LA1RD`.
-/

namespace H157488.Prod

open TM

inductive St where
  | AA | BB | CC | CF | DD | EC | FE
  deriving DecidableEq, Repr

def trans : St → Bool → Option (Bool × Dir × St)
  | .AA, false => some (true, .R, .BB)
  | .AA, true => some (true, .L, .DD)
  | .BB, false => some (true, .R, .CC)
  | .BB, true => some (true, .R, .FE)
  | .CC, false => some (true, .L, .AA)
  | .CC, true => none
  | .CF, false => none
  | .CF, true => some (true, .R, .DD)
  | .DD, false => some (true, .R, .EC)
  | .DD, true => some (false, .L, .BB)
  | .EC, false => none
  | .EC, true => some (false, .R, .AA)
  | .FE, false => some (false, .L, .AA)
  | .FE, true => some (true, .R, .CF)

def text : String := "1RB1LE_1RC1RG_1LA---_---1RE_1RF0LB_---0RA_0LA1RD"

abbrev Config := TM.Cfg St
abbrev step := TM.step trans
abbrev steps := TM.steps trans
abbrev init : Config := TM.blankCfg .AA

/-- This machine's state in a paired state. -/
def fst : St → H157488.St
  | .AA => .A | .BB => .B | .CC => .C | .CF => .C | .DD => .D | .EC => .E | .FE => .F

/-- The twin's state in a paired state. -/
def snd : St → H157488.Twin.St
  | .AA => .A | .BB => .B | .CC => .C | .CF => .F | .DD => .D | .EC => .C | .FE => .E

end H157488.Prod
