MACHINE = "1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE"
DIR = "holdouts/1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE/lean"
IMPORTS = ['Orbit']
THEOREM = 'Orbit.lean: halts_iff (next on X 1 N, N even)'
START = [22]
BOX = 250
LEAN = r"""
open H167198
def fzCfg (xs : List Nat) : Config := X 1 xs[0]!
def fzNext (xs : List Nat) : Fz.Res := match next xs[0]! with | some n => .ok [n] | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! % 2 == 0
"""
