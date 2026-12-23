MACHINE = "1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB"
DIR = "holdouts/1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB/lean"
IMPORTS = ['Map']
THEOREM = 'Map.lean: halts_iff (sample_step for every p, r ≥ 1, with its step count)'
START = [3, 1]
LEAN = r"""
open H86694
def fzCfg (xs : List Nat) : Config := S xs[0]! xs[1]!
def fzNext (xs : List Nat) : Fz.Res := match f xs[0]! xs[1]! with | some (p, r) => .ok [p, r] | none => .halt
def fzDom (xs : List Nat) : Bool := 1 ≤ xs[0]! && 1 ≤ xs[1]!
def fzCost (xs : List Nat) : Nat := cost xs[0]! xs[1]!
"""
