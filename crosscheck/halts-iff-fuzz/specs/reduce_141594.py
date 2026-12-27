MACHINE = "1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF"
DIR = "holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/lean"
IMPORTS = ['Reduce']
THEOREM = 'Reduce.lean: halts_iff (mstep on gap b ls rs with Inv)'
START = [3, 0]
LENS = [2, 3, 4, 5, 6, 7]
BOX = 0
LEAN = r"""
open H141594
def fzE : MS → Fz.Res
  | .gap b ls rs => .ok (b :: ls.length :: ls ++ rs)
  | .halt => .halt
  | .stuck => .out
def fzLs (xs : List Nat) : List Nat := (xs.drop 2).take xs[1]!
def fzRs (xs : List Nat) : List Nat := (xs.drop 2).drop xs[1]!
def fzCfg (xs : List Nat) : Config := gap xs[0]! (fzLs xs) (fzRs xs)
def fzNext (xs : List Nat) : Fz.Res := fzE (mstep xs[0]! (fzLs xs) (fzRs xs))
def fzDom (xs : List Nat) : Bool := xs.length ≥ 2 && 1 ≤ xs[0]! && (fzLs xs).all (1 ≤ ·) && (fzRs xs).tail.all (1 ≤ ·) && xs[1]! + 2 ≤ xs.length
"""
