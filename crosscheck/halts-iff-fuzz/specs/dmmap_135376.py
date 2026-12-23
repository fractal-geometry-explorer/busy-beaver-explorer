MACHINE = "1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC"
DIR = "holdouts/1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/lean"
IMPORTS = ['DMMap']
THEOREM = 'DMMap.lean: halts_iff (step_state for every C k a b)'
START = [0, 2, 0]
LEAN = r"""
open H135376
def fzCfg (xs : List Nat) : Config := enc (.C xs[0]! xs[1]! xs[2]!)
def fzNext (xs : List Nat) : Fz.Res := match next (.C xs[0]! xs[1]! xs[2]!) with | some (.C k a b) => .ok [k, a, b] | none => .halt
def fzDom (_ : List Nat) : Bool := true
"""
