MACHINE = "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD"
DIR = "holdouts/1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD/lean"
IMPORTS = ['Phases']
THEOREM = 'Phases.lean: halts_iff (next_sound for every frame)'
START = [0, 0, 0, 2]
LEAN = r"""
open H97525
def fzS (xs : List Nat) : Ph :=
  match xs[0]! with
  | 0 => .z xs[1]! xs[2]! xs[3]!
  | 1 => .y xs[1]! xs[2]! xs[3]!
  | 2 => .w xs[1]! xs[2]! xs[3]!
  | 3 => .u xs[1]! xs[2]! xs[3]!
  | 4 => .Z xs[1]! xs[2]! xs[3]!
  | 5 => .Y xs[1]! xs[2]! xs[3]!
  | 6 => .W xs[1]! xs[2]! xs[3]!
  | _ => .U xs[1]! xs[2]! xs[3]!
def fzE : Ph → List Nat
  | .z v0 v1 v2 => [0, v0, v1, v2]
  | .y v0 v1 v2 => [1, v0, v1, v2]
  | .w v0 v1 v2 => [2, v0, v1, v2]
  | .u v0 v1 v2 => [3, v0, v1, v2]
  | .Z v0 v1 v2 => [4, v0, v1, v2]
  | .Y v0 v1 v2 => [5, v0, v1, v2]
  | .W v0 v1 v2 => [6, v0, v1, v2]
  | .U v0 v1 v2 => [7, v0, v1, v2]

def fzCfg (xs : List Nat) : Config := (fzS xs).cfg
def fzNext (xs : List Nat) : Fz.Res := match next (fzS xs) with | some s => .ok (fzE s) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! < 8 && xs.length == 4
"""
