MACHINE = "1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA"
DIR = "holdouts/1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA/lean"
IMPORTS = ['Reset']
THEOREM = 'Reset.lean: halts_iff (F on the nodes z t and rs d)'
START = [0, 0]
BOX = 0
LEAN = r"""
open H165234
def fzS (xs : List Nat) : Node := if xs[0]! == 0 then .z xs[1]! else .rs xs[1]!
def fzCfg (xs : List Nat) : Config := (fzS xs).cfg
def fzNext (xs : List Nat) : Fz.Res :=
  match F (fzS xs) with | some (.z t) => .ok [0, t] | some (.rs d) => .ok [1, d] | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! ≤ 1
"""
