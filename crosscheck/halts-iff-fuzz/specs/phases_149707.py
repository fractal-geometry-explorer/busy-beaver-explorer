MACHINE = "1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD"
DIR = "holdouts/1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD/lean"
IMPORTS = ['Phases']
THEOREM = 'Phases.lean: halts_iff (next_sound for every phase; ps a c with c ≤ 1 halts)'
START = 'H149707.Ph.ps 0 2'
STATE = 'Ph'
LEAN = r"""
open H149707

def fzCfg (s : Ph) : Config := s.cfg
def fzNext (s : Ph) : Fz.ResT (Ph) := match next s with
  | some t => .ok t
  | none => match s with | .ps _ c => if c ≤ 1 then .halt else .out | _ => .out  -- ps_halts; next_none needs Good
def fzDom (s : Ph) : Bool := true
"""
