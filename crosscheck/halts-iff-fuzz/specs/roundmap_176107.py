MACHINE = "1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD"
DIR = "holdouts/1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD/lean"
IMPORTS = ['Reduction']
THEOREM = 'Reduction.lean: round_next and round_halt for roundMap (behind halts_iff)'
START = '((3 : Nat), ([] : List Bool))'
STATE = 'Nat × List Bool'
LEAN = r"""
open H176107
def fzCfg (s : Nat × List Bool) : Config := R0 s.1 s.2
def fzNext (s : Nat × List Bool) : Fz.ResT (Nat × List Bool) := match roundMap s with | .next t => .ok t | .halt => .halt | .stuck => .out
def fzDom (_ : Nat × List Bool) : Bool := true
"""
