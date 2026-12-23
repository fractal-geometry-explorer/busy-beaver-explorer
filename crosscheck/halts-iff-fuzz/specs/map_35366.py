MACHINE = "1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA"
DIR = "holdouts/1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA/lean"
IMPORTS = ['Map']
THEOREM = 'Map.lean: halts_iff (round_ok, round_halt for every a c)'
START = [74, 30]
LEAN = r"""
open H35366
def fzCfg (xs : List Nat) : Config := K2 xs[0]! xs[1]!
def fzNext (xs : List Nat) : Fz.Res :=
  match mapc xs[0]! xs[1]! with | .ok a c => .ok [a, c] | .halt => .halt | .small => .out
def fzDom (_ : List Nat) : Bool := true
"""
