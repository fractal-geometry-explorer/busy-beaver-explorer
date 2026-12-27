MACHINE = "1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE"
DIR = "holdouts/1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE/lean"
IMPORTS = ['Orbit']
THEOREM = 'Iff.lean: halts_iff (pstep on P n, with its step count)'
START = [4]
BOX = 250
LEAN = r"""
open H50372
def fzCfg (xs : List Nat) : Config := P xs[0]!
def fzNext (xs : List Nat) : Fz.Res := match pstep xs[0]! with | .go n _ => .ok [n] | .halt _ => .halt | .unknown => .out
def fzDom (_ : List Nat) : Bool := true
def fzCost (xs : List Nat) : Nat := match pstep xs[0]! with | .go _ t => t | _ => 0
"""
