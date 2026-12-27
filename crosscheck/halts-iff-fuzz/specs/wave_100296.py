MACHINE = "1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD"
DIR = "holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD/lean"
IMPORTS = ['Wave']
THEOREM = 'Wave.lean: halts_iff (next_some, next_none for every list with Inv)'
START = [4, 6, 8, 5]
LENS = [1, 2, 3, 4, 5, 6]
BOX = 0
LEAN = r"""
open H100296
def fzCfg (xs : List Nat) : Config := S0 xs
def fzNext (xs : List Nat) : Fz.Res := match next xs with | some ys => .ok ys | none => .halt
def fzGood : List Nat → Bool
  | [] => true
  | [d] => 1 ≤ d
  | d :: e :: ds => 2 ≤ d && fzGood (e :: ds)
def fzDom (xs : List Nat) : Bool := xs ≠ [] && fzGood xs
"""
