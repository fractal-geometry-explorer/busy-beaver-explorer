MACHINE = "1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE"
DIR = "holdouts/" + MACHINE + "/lean"
IMPORTS = ["Map"]
THEOREM = "Map.lean: halts_iff (next_ok, next_halt for every a b c k)"
START = [15, 7, 7, 1]
LEAN = r"""
open H20053
def fzCfg (xs : List Nat) : Config := X xs[0]! xs[1]! xs[2]! xs[3]!
def fzNext (xs : List Nat) : Fz.Res :=
  match next xs[0]! xs[1]! xs[2]! xs[3]! with
  | .ok a b c k => .ok [a, b, c, k]
  | .halt => .halt
  | .stuck => .out
def fzDom (_ : List Nat) : Bool := true
"""
