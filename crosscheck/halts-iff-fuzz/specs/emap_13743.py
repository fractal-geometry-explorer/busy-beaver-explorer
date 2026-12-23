MACHINE = "1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA"
DIR = "holdouts/1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA/lean"
IMPORTS = ['Orbit']
THEOREM = 'HaltIff.lean: halts_iff_stuck (next on Ev F a b with a even, a ≥ 2, b ≥ 1, with step counts)'
START = [0, 4, 3]
LEAN = r"""
open H13743
def fzT (n : Nat) : Tag := if n == 0 then .U else .V
def fzCfg (xs : List Nat) : Config := Ev (fzT xs[0]!) xs[1]! xs[2]!
def fzNext (xs : List Nat) : Fz.Res :=
  match next (fzT xs[0]!) xs[1]! xs[2]! with | some (F, a, b, _) => .ok [if F = .U then 0 else 1, a, b] | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! ≤ 1 && xs[1]! % 2 == 0 && 2 ≤ xs[1]! && 1 ≤ xs[2]!
def fzCost (xs : List Nat) : Nat := match next (fzT xs[0]!) xs[1]! xs[2]! with | some (_, _, _, s) => s | none => 0
"""
