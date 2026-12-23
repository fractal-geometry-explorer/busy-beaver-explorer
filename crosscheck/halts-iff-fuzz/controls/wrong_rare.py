MACHINE = "1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA"
DIR = "holdouts/" + MACHINE + "/lean"
IMPORTS = ["Map"]
THEOREM = "NEGATIVE CONTROL: the true map with c off by one whenever a = 37"
START = [1, 1, 4]
LEAN = r"""
open H74998
def fzCfg (xs : List Nat) : Config := X xs[0]! xs[1]! xs[2]!
def fzNext (xs : List Nat) : Fz.Res :=
  match next xs[0]! xs[1]! xs[2]! with
  | .ok a b c => .ok [a, b, if a == 37 then c + 1 else c]
  | .halt => .halt
  | .stuck => .out
def fzDom (_ : List Nat) : Bool := true
"""
