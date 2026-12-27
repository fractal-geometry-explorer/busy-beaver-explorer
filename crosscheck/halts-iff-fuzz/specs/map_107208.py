MACHINE = "1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE"
DIR = "holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/lean"
IMPORTS = ['Map']
THEOREM = 'Map.lean: halts_iff_orbit (map_step for every p and r ≥ 1)'
START = [2, 1]
LEAN = r"""
open H107208
def fzCfg (xs : List Nat) : Config := W xs[0]! 0 xs[1]!
def fzNext (xs : List Nat) : Fz.Res := match f (xs[0]!, xs[1]!) with | some (p, r) => .ok [p, r] | none => .halt
def fzDom (xs : List Nat) : Bool := 1 ≤ xs[1]!
"""
