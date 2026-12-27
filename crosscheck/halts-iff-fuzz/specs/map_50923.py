MACHINE = "1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC"
DIR = "holdouts/1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC/lean"
IMPORTS = ['Map']
THEOREM = 'Map.lean: halts_iff (F on S c p b)'
START = [0, 1, 1]
LEAN = r"""
open H50923
def fzCfg (xs : List Nat) : Config := S xs[0]! xs[1]! xs[2]!
def fzNext (xs : List Nat) : Fz.Res := match F (xs[0]!, xs[1]!, xs[2]!) with | some (c, p, b) => .ok [c, p, b] | none => .halt
def fzDom (_ : List Nat) : Bool := true
"""
