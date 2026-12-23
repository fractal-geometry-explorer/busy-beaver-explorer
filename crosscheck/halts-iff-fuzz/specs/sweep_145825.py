MACHINE = "1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB"
DIR = "holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/lean"
IMPORTS = ['Orbit']
THEOREM = 'Orbit.lean: sweep_sound on E S p q r and Model.lean: from_P on P n, with exact step counts (the round map behind the reduction to G)'
START = '(Sum.inr 5 : Sum (List Nat × Nat × Nat × Nat) Nat)'
STATE = 'Sum (List Nat × Nat × Nat × Nat) Nat'
LEAN = r"""
open H145825
abbrev FzT := Sum (List Nat × Nat × Nat × Nat) Nat
def fzCfg : FzT → Config
  | .inl (S, p, q, r) => E S p q r
  | .inr n => P n
def fzNext : FzT → Fz.ResT FzT
  | .inl (S, p, q, r) => match sweep S p q r with
    | .e S p q r _ => .ok (.inl (S, p, q, r))
    | .toP n _ => .ok (.inr n)
    | .halt _ => .halt
    | .unknown => .out
  | .inr n => if 4 ≤ n then .ok (.inl ([], 2, n - 2, 2)) else .out
def fzDom (_ : FzT) : Bool := true
def fzCost : FzT → Nat
  | .inl (S, p, q, r) => match sweep S p q r with
    | .e _ _ _ _ t => t
    | .toP _ t => t
    | .halt t => t
    | .unknown => 0
  | .inr n => 5 * (n - 4) + 14
"""
