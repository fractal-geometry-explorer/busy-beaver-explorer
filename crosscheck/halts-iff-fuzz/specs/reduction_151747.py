MACHINE = "1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD"
DIR = "holdouts/1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD/lean"
IMPORTS = ['Reduction']
THEOREM = 'Reduction.lean: halts_iff (next on (k, u, v), u at least 3)'
START = [0, 3, 0]
LEAN = r"""
open H151747
def fzK (n : Nat) : K := if n == 0 then .p else .q
def fzCfg (xs : List Nat) : Config := enc (fzK xs[0]!) xs[1]! xs[2]!
def fzNext (xs : List Nat) : Fz.Res :=
  match next (fzK xs[0]!, xs[1]!, xs[2]!) with | some (k, u, v) => .ok [if k = .p then 0 else 1, u, v] | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! ≤ 1 && 3 ≤ xs[1]!
"""
