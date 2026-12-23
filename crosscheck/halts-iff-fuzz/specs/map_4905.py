MACHINE = "1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
DIR = "holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean"
IMPORTS = ['Map']
THEOREM = 'Map.lean: halts_iff (step_rel for every state)'
START = 'State.A [7]'
STATE = 'State'
LEAN = r"""
open H4905
deriving instance Repr for State
def fzCfg (s : State) : Config := (toF s).toCfg
def fzNext (s : State) : Fz.ResT (State) := match next s with | some t => .ok t | none => .halt
def fzDom (s : State) : Bool := true
"""
