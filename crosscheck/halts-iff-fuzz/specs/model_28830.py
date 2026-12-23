MACHINE = "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD"
DIR = "holdouts/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/lean"
IMPORTS = ['Model']
THEOREM = 'Model.lean: halts_iff (nxt on the X, Y, Z states)'
START = [0, 2, 0, 2]
LEAN = r"""
open H28830
def fzS (xs : List Nat) : St3 := match xs[0]! with | 0 => .X xs[1]! xs[2]! xs[3]! | 1 => .Y xs[1]! xs[2]! xs[3]! | _ => .Z xs[1]! xs[3]!
def fzE : St3 → List Nat | .X a b c => [0, a, b, c] | .Y a b c => [1, a, b, c] | .Z a c => [2, a, 0, c]
def fzCfg (xs : List Nat) : Config := cfg (fzS xs)
def fzNext (xs : List Nat) : Fz.Res := match nxt (fzS xs) with | some s => .ok (fzE s) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! ≤ 2 && (xs[0]! != 2 || xs[2]! == 0)
"""
