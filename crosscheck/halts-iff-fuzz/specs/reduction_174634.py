MACHINE = "1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA"
DIR = "holdouts/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/lean"
IMPORTS = ['Reduction']
THEOREM = 'Reduction.lean: halts_iff (next on r n m and z k)'
START = [1, 1, 0]
LEAN = r"""
open H174634
def fzS (xs : List Nat) : S2 := if xs[0]! == 0 then .r xs[1]! xs[2]! else .z xs[1]!
def fzCfg (xs : List Nat) : Config := enc (fzS xs)
def fzNext (xs : List Nat) : Fz.Res :=
  match next (fzS xs) with | some (.r n m) => .ok [0, n, m] | some (.z k) => .ok [1, k, 0] | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! ≤ 1 && (xs[0]! == 0 || xs[2]! == 0)
"""
