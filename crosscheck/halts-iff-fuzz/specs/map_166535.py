MACHINE = "1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA"
DIR = "holdouts/1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA/lean"
IMPORTS = ['Map']
THEOREM = 'Map.lean: halts_iff (next_reach; halt at m = 1, n % 3 = 1)'
START = [14, 5]
LEAN = r"""
open H166535
def fzCfg (xs : List Nat) : Config := P xs[0]! xs[1]!
def fzNext (xs : List Nat) : Fz.Res :=
  if xs[1]! < 3 then .out else
  match next xs[0]! xs[1]! with | some (m, n) => .ok [m, n] | none => .halt
def fzDom (_ : List Nat) : Bool := true
"""
