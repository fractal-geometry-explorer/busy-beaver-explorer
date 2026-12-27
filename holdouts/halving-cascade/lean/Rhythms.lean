import Ground
import Nine

/-!
# The rhythms of the nine machines, for the fast run of `Ground.lean`

Written by `py/deep.py`.  On alternating ground the core's states go round `b c a b` to the right and `f a` to the left.
-/

namespace Deep

open TM Core Ground Nine

/-- `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` -/
def H5380r : Rhythm H5380 where
  R := fun s v => match s, v with
    | .E, false => 2 | .F, true => 2 | .C, false => 2 | .E, true => 2 | _, _ => 0
  L := fun s v => match s, v with
    | .D, false => 1 | .C, true => 1 | _, _ => 0
  hR := by intro s v; cases s <;> cases v <;> decide
  hL := by intro s v; cases s <;> cases v <;> decide

def H5380run (N : Nat) : Bool := makes H5380r N N 0 (start .A)

/-- `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` -/
def H144929r : Rhythm (mir H144929) where
  R := fun s v => match s, v with
    | .D, false => 2 | .E, true => 2 | .C, false => 2 | .D, true => 2 | _, _ => 0
  L := fun s v => match s, v with
    | .B, false => 1 | .C, true => 1 | _, _ => 0
  hR := by intro s v; cases s <;> cases v <;> decide
  hL := by intro s v; cases s <;> cases v <;> decide

def H144929run (N : Nat) : Bool := makes H144929r N N 0 (start .A)

/-- `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` -/
def H78071r : Rhythm H78071 where
  R := fun s v => match s, v with
    | .E, false => 2 | .F, true => 2 | .D, false => 2 | .E, true => 2 | _, _ => 0
  L := fun s v => match s, v with
    | .C, false => 1 | .D, true => 1 | _, _ => 0
  hR := by intro s v; cases s <;> cases v <;> decide
  hL := by intro s v; cases s <;> cases v <;> decide

def H78071run (N : Nat) : Bool := makes H78071r N N 0 (start .A)

/-- `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` -/
def H25733r : Rhythm (mir H25733) where
  R := fun s v => match s, v with
    | .C, false => 2 | .D, true => 2 | .B, false => 2 | .C, true => 2 | _, _ => 0
  L := fun s v => match s, v with
    | .A, false => 1 | .B, true => 1 | _, _ => 0
  hR := by intro s v; cases s <;> cases v <;> decide
  hL := by intro s v; cases s <;> cases v <;> decide

def H25733run (N : Nat) : Bool := makes H25733r N N 0 (start .A)

/-- `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` -/
def H173888r : Rhythm H173888 where
  R := fun s v => match s, v with
    | .F, false => 2 | .A, true => 2 | .D, false => 2 | .F, true => 2 | _, _ => 0
  L := fun s v => match s, v with
    | .E, false => 1 | .D, true => 1 | _, _ => 0
  hR := by intro s v; cases s <;> cases v <;> decide
  hL := by intro s v; cases s <;> cases v <;> decide

def H173888run (N : Nat) : Bool := makes H173888r N N 0 (start .A)

/-- `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` -/
def H129932r : Rhythm H129932 where
  R := fun s v => match s, v with
    | .B, false => 2 | .C, true => 2 | .A, false => 2 | .B, true => 2 | _, _ => 0
  L := fun s v => match s, v with
    | .F, false => 1 | .A, true => 1 | _, _ => 0
  hR := by intro s v; cases s <;> cases v <;> decide
  hL := by intro s v; cases s <;> cases v <;> decide

def H129932run (N : Nat) : Bool := makes H129932r N N 0 (start .A)

/-- `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` -/
def H51276r : Rhythm H51276 where
  R := fun s v => match s, v with
    | .B, false => 2 | .C, true => 2 | .A, false => 2 | .B, true => 2 | _, _ => 0
  L := fun s v => match s, v with
    | .F, false => 1 | .A, true => 1 | _, _ => 0
  hR := by intro s v; cases s <;> cases v <;> decide
  hL := by intro s v; cases s <;> cases v <;> decide

def H51276run (N : Nat) : Bool := makes H51276r N N 0 (start .A)

/-- `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` -/
def H111043r : Rhythm H111043 where
  R := fun s v => match s, v with
    | .A, false => 2 | .B, true => 2 | .F, false => 2 | .A, true => 2 | _, _ => 0
  L := fun s v => match s, v with
    | .E, false => 1 | .F, true => 1 | _, _ => 0
  hR := by intro s v; cases s <;> cases v <;> decide
  hL := by intro s v; cases s <;> cases v <;> decide

def H111043run (N : Nat) : Bool := makes H111043r N N 0 (start .A)

/-- `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` -/
def H28668r : Rhythm H28668 where
  R := fun s v => match s, v with
    | .A, false => 2 | .B, true => 2 | .F, false => 2 | .A, true => 2 | _, _ => 0
  L := fun s v => match s, v with
    | _, _ => 0
  hR := by intro s v; cases s <;> cases v <;> decide
  hL := by intro s v; cases s <;> cases v <;> decide

def H28668run (N : Nat) : Bool := makes H28668r N N 0 (start .A)

end Deep
