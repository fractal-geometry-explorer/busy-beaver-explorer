MACHINE = "1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE"
DIR = "holdouts/1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE/lean"
IMPORTS = ['Phase1']
THEOREM = 'Phase1.lean: halts_iff_orbit (next on S n, n ≥ 1)'
START = [1]
BOX = 60
SEED_MAX = 60
LEAN = r"""
open H87254
def fzCfg (xs : List Nat) : Config := S xs[0]!
def fzNext (xs : List Nat) : Fz.Res := match next xs[0]! with | some n => .ok [n] | none => .halt
def fzDom (xs : List Nat) : Bool := 1 ≤ xs[0]!
"""
ORBIT_KMAX = 5  # the map grows doubly exponentially: step 6 is already out of reach

