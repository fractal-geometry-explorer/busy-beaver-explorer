MACHINE = "1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB"
DIR = "holdouts/1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB/lean"
IMPORTS = ['Map']
THEOREM = 'Map.lean: halts_iff (G on every node v gs bs)'
START = [1, 1]
LENS = [2, 3, 4, 5, 6, 7]
BOX = 0
LEAN = r"""
open H140043
def fzS (xs : List Nat) : Node := .v (xs.tail.take xs[0]!) (xs.tail.drop xs[0]!)
def fzCfg (xs : List Nat) : Config := (fzS xs).cfg
def fzNext (xs : List Nat) : Fz.Res := match G (fzS xs) with | some (.v gs bs) => .ok (gs.length :: gs ++ bs) | none => .halt
def fzDom (_ : List Nat) : Bool := true
"""
