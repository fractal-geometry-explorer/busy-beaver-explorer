MACHINE = "1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB"
DIR = "holdouts/1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB/lean"
IMPORTS = ['DMMap']
THEOREM = "DMMap.lean: deepmind_halts_iff (step_enc for every state of DeepMind's map)"
START = [2, 0, 1, 0]
LEAN = r"""
open H48788
def fzS (xs : List Nat) : DM.State :=
  match xs[0]! with
  | 0 => .S0z xs[1]! xs[2]!
  | 1 => .S0p xs[1]! xs[2]! xs[3]!
  | 2 => .T1 xs[1]! xs[2]!
  | 3 => .T0 xs[1]! xs[2]!
  | 4 => .T11 xs[1]! xs[2]!
  | 5 => .T3 xs[1]! xs[2]!
  | 6 => .T10 xs[1]! xs[2]!
  | 7 => .Tn xs[1]!
  | 8 => .Ea xs[1]!
  | 9 => .Eb xs[1]! xs[2]!
  | 10 => .Ec xs[1]!
  | _ => .Ed xs[1]! xs[2]!
def fzE : DM.State → List Nat
  | .S0z v0 v1 => [0, v0, v1, 0]
  | .S0p v0 v1 v2 => [1, v0, v1, v2]
  | .T1 v0 v1 => [2, v0, v1, 0]
  | .T0 v0 v1 => [3, v0, v1, 0]
  | .T11 v0 v1 => [4, v0, v1, 0]
  | .T3 v0 v1 => [5, v0, v1, 0]
  | .T10 v0 v1 => [6, v0, v1, 0]
  | .Tn v0 => [7, v0, 0, 0]
  | .Ea v0 => [8, v0, 0, 0]
  | .Eb v0 v1 => [9, v0, v1, 0]
  | .Ec v0 => [10, v0, 0, 0]
  | .Ed v0 v1 => [11, v0, v1, 0]

def fzCfg (xs : List Nat) : Config := enc (fzS xs)
def fzNext (xs : List Nat) : Fz.Res := match DM.next (fzS xs) with | some s => .ok (fzE s) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! < 12 && xs.length == 4
"""
