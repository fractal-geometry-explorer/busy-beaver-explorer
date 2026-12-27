MACHINE = "1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD"
DIR = "holdouts/1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD/lean"
IMPORTS = ['Macro']
THEOREM = 'Macro.lean: halts_iff (g_step for b ≠ 1, c ≥ 1; halt at b = 1)'
START = [3, 1]
LEAN = r"""
open H101957
def fzCfg (xs : List Nat) : Config := X xs[0]! xs[1]!
def fzNext (xs : List Nat) : Fz.Res := if xs[0]! = 1 then .halt else let y := g (xs[0]!, xs[1]!); .ok [y.1, y.2]
def fzDom (xs : List Nat) : Bool := 1 ≤ xs[1]!
"""
