MACHINE = "1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA"
DIR = "holdouts/1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA/lean"
IMPORTS = ['Visit']
THEOREM = 'Visit.lean: halts_iff (visit_sound_big: first run even and ≥ 12, other runs ≥ 1)'
START = [12, 1, 1, 1, 1, 1, 1, 1, 1, 1]
LENS = [2, 3, 4, 5, 6, 8, 10]
BOX = 0
LEAN = r"""
open H175628
def fzCfg (xs : List Nat) : Config := V xs
def fzNext (xs : List Nat) : Fz.Res := match visit xs with | some ys => .ok ys | none => .halt
def fzDom (xs : List Nat) : Bool := xs ≠ [] && xs[0]! % 2 == 0 && 12 ≤ xs[0]! && xs.tail.all (1 ≤ ·)
"""
ORBIT_KMAX = 600  # the map is slow to evaluate on its long states
