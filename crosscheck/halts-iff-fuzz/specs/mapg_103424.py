MACHINE = "1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---"
DIR = "holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/lean"
IMPORTS = ['MapG']
THEOREM = 'MapG.lean: halts_iff (phiG on phase starts PS M (enc T), M ≥ 5)'
START = '(9, [])'
STATE = 'Nat × List Nat'
SEEDS = ['(9, [3, 1])', '(11, [6])', '(14, [2, 2, 5])']
LEAN = r"""
open H103424
def fzCfg (s : Nat × List Nat) : Config := PS s.1 (enc s.2)
def fzNext (s : Nat × List Nat) : Fz.ResT (Nat × List Nat) :=
  match phiG s with | .ps M T => .ok (M, T) | .halt => .halt | _ => .out
def fzDom (s : Nat × List Nat) : Bool := 5 ≤ s.1
"""
