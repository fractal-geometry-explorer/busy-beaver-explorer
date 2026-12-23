MACHINE = "1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE"
DIR = "holdouts/1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE/lean"
IMPORTS = ['Phases']
THEOREM = 'Phases.lean: halts_iff (next_sound for every phase; e x z with z ≤ 1 halts)'
START = [1, 0, 2, 0]
LEAN = r"""
open H137865
def fzS (xs : List Nat) : Ph := match xs[0]! with | 0 => .e xs[1]! xs[2]! | 1 => .r xs[1]! xs[2]! | _ => .q xs[1]! xs[2]! xs[3]!
def fzE : Ph → List Nat | .e x z => [0, x, z, 0] | .r x y => [1, x, y, 0] | .q m k t => [2, m, k, t]
def fzCfg (xs : List Nat) : Config := (fzS xs).cfg
def fzNext (xs : List Nat) : Fz.Res := match next (fzS xs) with | some s => .ok (fzE s) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! ≤ 2 && (xs[0]! == 2 || xs[3]! == 0)
"""
