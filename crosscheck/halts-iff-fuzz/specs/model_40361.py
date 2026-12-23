MACHINE = "1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---"
DIR = "holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/lean"
IMPORTS = ['Model']
THEOREM = 'Model.lean: halts_iff_model, halts_iff_runM (bounceM on every counter state)'
START = '(0, [(1, 5), (0, 0)])'
STATE = 'Nat × List (Nat × Nat)'
LEAN = r"""
open H40361
def fzCfg (s : Nat × List (Nat × Nat)) : Config := ccfg s.1 s.2
def fzNext (s : Nat × List (Nat × Nat)) : Fz.ResT (Nat × List (Nat × Nat)) :=
  match bounceM s.1 s.2 with | .next n G => .ok (n, G) | .halt => .halt | .stuck => .out
def fzDom (_ : Nat × List (Nat × Nat)) : Bool := true
"""
