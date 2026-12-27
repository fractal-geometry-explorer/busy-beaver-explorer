MACHINE = "1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE"
DIR = "holdouts/1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE/lean"
IMPORTS = ['Map']
THEOREM = 'Map.lean: halts_iff (F_sem for every Good node)'
START = [0, 0, 0, 2, 0]
LEAN = r"""
open H21883
def fzO (xs : List Nat) : Option Nat := if xs[1]! == 0 then none else some xs[2]!
def fzS (xs : List Nat) : Node := if xs[0]! == 0 then .vis (fzO xs) xs[3]! xs[4]! else .rs xs[1]!
def fzE : Node → List Nat
  | .vis none a b => [0, 0, 0, a, b]
  | .vis (some c) a b => [0, 1, c, a, b]
  | .rs n => [1, n, 0, 0, 0]
def fzCfg (xs : List Nat) : Config := (fzS xs).cfg
def fzNext (xs : List Nat) : Fz.Res := match F (fzS xs) with | some s => .ok (fzE s) | none => .halt
def fzDom (xs : List Nat) : Bool :=
  xs[0]! ≤ 1 && xs[1]! ≤ 1 && (xs[0]! == 1 || 2 ≤ xs[3]! || (xs[3]! == 1 && xs[1]! == 0))
"""
