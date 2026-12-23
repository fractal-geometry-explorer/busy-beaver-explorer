MACHINE = "1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC"
DIR = "holdouts/1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC/lean"
IMPORTS = ['EvIff']
THEOREM = 'EvIff.lean: halts_iff (hstep for every state of the event map)'
START = 'H279.s0'
STATE = 'S'
LEAN = r"""
open H279
deriving instance Repr for S
def fzCfg (s : S) : Config := cfg s
def fzNext (s : S) : Fz.ResT (S) := match next s with | some t => .ok t | none => .halt
def fzDom (s : S) : Bool := true
"""
