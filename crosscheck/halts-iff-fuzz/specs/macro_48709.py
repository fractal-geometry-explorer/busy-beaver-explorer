MACHINE = "1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB"
DIR = "holdouts/1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB/lean"
IMPORTS = ['Macro']
THEOREM = 'Macro.lean: halts_iff (next on Dc k 0 z)'
START = [0, 5]
LEAN = r"""
open H48709
def fzCfg (xs : List Nat) : Config := Dc xs[0]! 0 xs[1]!
def fzNext (xs : List Nat) : Fz.Res :=
  match next xs[0]! xs[1]! with | some (k, z) => .ok [k, z] | none => .halt
def fzDom (_ : List Nat) : Bool := true
"""
