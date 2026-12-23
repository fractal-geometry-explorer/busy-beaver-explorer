MACHINE = "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"
DIR = "holdouts/1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA/lean"
IMPORTS = ['Macro']
THEOREM = 'Macro.lean: halts_iff (nxt_sound, nxt_halt for a ≥ 2): the Antihydra walk'
START = [2, 7]
LEAN = r"""
open H9785
def fzCfg (xs : List Nat) : Config := Q xs[0]! xs[1]! 2
def fzNext (xs : List Nat) : Fz.Res := match nxt (xs[0]!, xs[1]!) with | some (p, a) => .ok [p, a] | none => .halt
def fzDom (xs : List Nat) : Bool := 2 ≤ xs[1]!
"""
