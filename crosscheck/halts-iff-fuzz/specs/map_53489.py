MACHINE = "1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC"
DIR = "holdouts/1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC/lean"
IMPORTS = ['Map']
THEOREM = 'Map.lean: halts_iff (sample_step for every p, r ≥ 1, with its step count)'
START = [2, 2]
LEAN = r"""
open H53489
def fzCfg (xs : List Nat) : Config := S xs[0]! xs[1]!
def fzNext (xs : List Nat) : Fz.Res := match f xs[0]! xs[1]! with | some (p, r) => .ok [p, r] | none => .halt
def fzDom (xs : List Nat) : Bool := 1 ≤ xs[0]! && 1 ≤ xs[1]!
def fzCost (xs : List Nat) : Nat := cost xs[0]! xs[1]!
"""
