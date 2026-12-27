MACHINE = "1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---"
DIR = "holdouts/1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---/lean"
IMPORTS = ['Cascade']
THEOREM = 'Cascade.lean: halts_iff (orbit of F on lists of block sizes)'
START = [1, 1]
LENS = [1, 2, 3, 4, 5]
BOX = 0
LEAN = r"""
open H95916
def fzCfg (xs : List Nat) : Config := Wall xs
def fzNext (xs : List Nat) : Fz.Res := match F xs with | some ys => .ok ys | none => .halt
def fzDom (xs : List Nat) : Bool := xs ≠ [] && xs.all (1 ≤ ·)
"""
