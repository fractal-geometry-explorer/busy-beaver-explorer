MACHINE = "1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF"
DIR = "holdouts/1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/lean"
IMPORTS = ['Wave']
THEOREM = 'Wave.lean: halts_iff (next_some, next_none for every list with Inv)'
START = [26, 13, 9, 6]
LENS = [1, 2, 3, 4, 5, 6]
BOX = 0
LEAN = r"""
open H141118
def fzCfg (xs : List Nat) : Config := S0 xs
def fzNext (xs : List Nat) : Fz.Res := match next xs with | some ys => .ok ys | none => .halt
def fzDom (xs : List Nat) : Bool := xs ≠ [] && xs.all (1 ≤ ·)
"""
