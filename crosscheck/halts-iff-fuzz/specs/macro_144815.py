MACHINE = "1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB"
DIR = "holdouts/1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB/lean"
IMPORTS = ['Macro']
THEOREM = 'Macro.lean: halts_iff (f on P n)'
START = [4]
BOX = 250
LEAN = r"""
open H144815
def fzCfg (xs : List Nat) : Config := P xs[0]!
def fzNext (xs : List Nat) : Fz.Res := match f xs[0]! with | some n => .ok [n] | none => .halt
def fzDom (xs : List Nat) : Bool := 1 ≤ xs[0]!
"""
