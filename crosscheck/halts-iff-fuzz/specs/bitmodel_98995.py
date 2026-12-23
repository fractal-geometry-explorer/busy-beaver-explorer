MACHINE = "1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA"
DIR = "holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/lean"
IMPORTS = ['BitModel']
THEOREM = 'BitModel.lean: halts_iff_model (next on the word at a turn)'
START = '[false, true]'
STATE = 'List Bool'
LEAN = r"""
open H98995

def fzCfg (s : List Bool) : Config := Turn s
def fzNext (s : List Bool) : Fz.ResT (List Bool) := match next s with | some t => .ok t | none => .halt
def fzDom (s : List Bool) : Bool := true
"""
ORBIT_KMAX = 600  # the map is slow to evaluate on its long states
