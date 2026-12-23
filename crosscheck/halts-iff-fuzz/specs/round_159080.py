MACHINE = "1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE"
DIR = "holdouts/1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE/lean"
IMPORTS = ['Round']
THEOREM = 'Round.lean: halts_iff (round_ok for every Valid i j J)'
START = [3, 1, 0]
LEAN = r"""
open H159080
def fzCfg (xs : List Nat) : Config := Rc xs[0]! xs[1]! (xs[2]! != 0)
def fzNext (xs : List Nat) : Fz.Res :=
  match next xs[0]! xs[1]! (xs[2]! != 0) with | some (i, j, J) => .ok [i, j, if J then 1 else 0] | none => .halt
def fzDom (xs : List Nat) : Bool := 1 ≤ xs[0]! && 1 ≤ xs[1]! && (xs[2]! == 0 || 2 ≤ xs[1]!) && xs[2]! ≤ 1
"""
