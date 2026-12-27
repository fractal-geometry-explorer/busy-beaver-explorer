MACHINE = "1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE"
DIR = "holdouts/1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE/lean"
IMPORTS = ['Reduction']
THEOREM = 'Reduction.lean: halts_iff (K_step with its step count; halt at a = 1)'
START = [0, 2]
LEAN = r"""
open H31371
def fzCfg (xs : List Nat) : Config := K xs[0]! xs[1]!
def fzNext (xs : List Nat) : Fz.Res := if xs[0]! = 1 then .halt else let y := F (xs[0]!, xs[1]!); .ok [y.1, y.2]
def fzDom (xs : List Nat) : Bool := xs[0]! != 0 || 1 ≤ xs[1]!
def fzCost (xs : List Nat) : Nat := T (xs[0]!, xs[1]!)
"""
