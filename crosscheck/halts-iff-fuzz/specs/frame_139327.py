MACHINE = "1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF"
DIR = "holdouts/1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF/lean"
IMPORTS = ['Frame']
THEOREM = 'Frame.lean: halts_iff (next_sound for every token state)'
START = 'H139327.start'
STATE = 'MS'
LEAN = r"""
open H139327

def fzCfg (s : MS) : Config := s.cfg
def fzNext (s : MS) : Fz.ResT (MS) := match next s with | some t => .ok t | none => .halt
def fzDom (s : MS) : Bool := true
"""
