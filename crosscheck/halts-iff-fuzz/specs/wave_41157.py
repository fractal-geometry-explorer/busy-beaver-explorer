MACHINE = "1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF"
DIR = "holdouts/1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF/lean"
IMPORTS = ['Wave']
THEOREM = 'Wave.lean: halts_iff (next_some, next_none for every list with Inv)'
START = [26, 13, 9, 6]
LENS = [1, 2, 3, 4, 5, 6]
BOX = 0
LEAN = r"""
open H41157
def fzCfg (xs : List Nat) : Config := S0 xs
def fzNext (xs : List Nat) : Fz.Res := match next xs with | some ys => .ok ys | none => .halt
def fzDom (xs : List Nat) : Bool := xs ≠ [] && xs.all (1 ≤ ·)
"""
