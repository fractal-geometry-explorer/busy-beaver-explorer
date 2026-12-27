MACHINE = "1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC"
DIR = "holdouts/1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC/lean"
IMPORTS = ['Round']
THEOREM = 'Round.lean: halts_iff (next on E m k)'
START = [8, 1]
LEAN = r"""
open H91443
def fzCfg (xs : List Nat) : Config := E xs[0]! xs[1]!
def fzNext (xs : List Nat) : Fz.Res := match next xs[0]! xs[1]! with | some (m, k) => .ok [m, k] | none => .halt
def fzDom (_ : List Nat) : Bool := true
"""
