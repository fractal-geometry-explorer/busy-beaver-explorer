MACHINE = "1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD"
DIR = "holdouts/1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD/lean"
IMPORTS = ['MapThm']
THEOREM = 'MapThm.lean: halts_iff (mstep on Kc x m s)'
START = '(7, 1, false)'
STATE = 'Nat × Nat × Bool'
LEAN = r"""
open H26350

def fzCfg (s : Nat × Nat × Bool) : Config := Kc s.1 s.2.1 s.2.2
def fzNext (s : Nat × Nat × Bool) : Fz.ResT (Nat × Nat × Bool) := match mstep s.1 s.2.1 s.2.2 with | some t => .ok t | none => .halt
def fzDom (s : Nat × Nat × Bool) : Bool := true
"""
