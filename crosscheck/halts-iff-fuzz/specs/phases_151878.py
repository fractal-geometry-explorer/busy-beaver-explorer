MACHINE = "1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE"
DIR = "holdouts/1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE/lean"
IMPORTS = ['Phases']
THEOREM = 'Phases.lean: halts_iff (next_sound for every frame)'
START = 'H151878.Ph.g 0 1'
STATE = 'Ph'
LEAN = r"""
open H151878

def fzCfg (s : Ph) : Config := s.cfg
def fzNext (s : Ph) : Fz.ResT (Ph) := match next s with | some t => .ok t | none => .halt
def fzDom (s : Ph) : Bool := true
"""
