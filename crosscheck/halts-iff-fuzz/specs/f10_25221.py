MACHINE = "1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA"
DIR = "holdouts/F10-doubling/lean"
IMPORTS = ['Doubling']
THEOREM = 'F10-doubling/lean/Doubling.lean: haltsX_iff (soundX for every Good frame of the shared map F10.nxt)'
START = 'F10.Fr.rd [3, 1]'
STATE = 'F10.Fr'
LEAN = r"""
open F10
deriving instance Repr for F10.Fr
def fzCfg (s : F10.Fr) : TM.Cfg H25221.St := cX s
def fzNext (s : F10.Fr) : Fz.ResT F10.Fr := match nxt s with | some t => .ok t | none => .halt
def fzDom : F10.Fr → Bool
  | .rd l => l.all (1 ≤ ·)
  | .hv l a _ _ ys => l.all (1 ≤ ·) && ys.all (1 ≤ ·) && (1 ≤ a || l.isEmpty)
"""
