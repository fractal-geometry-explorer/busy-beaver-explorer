MACHINE = "1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA"
DIR = "holdouts/1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA/lean"
IMPORTS = ['Reset']
THEOREM = 'Reset.lean: halts_iff (next on Ph x c six)'
START = [4, 4, 0]
LEAN = r"""
open H130861
def fzCfg (xs : List Nat) : Config := Ph xs[0]! xs[1]! (xs[2]! != 0)
def fzNext (xs : List Nat) : Fz.Res :=
  match next xs[0]! xs[1]! (xs[2]! != 0) with | some (x, c, six) => .ok [x, c, if six then 1 else 0] | none => .halt
def fzDom (xs : List Nat) : Bool := 1 ≤ xs[0]! && xs[2]! ≤ 1  -- next_spec has hx : 1 ≤ x
"""
