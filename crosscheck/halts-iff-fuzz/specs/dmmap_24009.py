MACHINE = "1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC"
DIR = "holdouts/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/lean"
IMPORTS = ['DMMap']
THEOREM = "DMMap.lean: deepmind_halts_iff (step_enc for every state of DeepMind's map)"
START = [0, 0, 0, 0, 0]
LEAN = r"""
open H24009
def fzS (xs : List Nat) : DM.State :=
  match xs[0]! with
  | 0 => .D7 xs[1]! xs[2]!
  | 1 => .D74 xs[1]! xs[2]!
  | 2 => .D75 xs[1]! xs[2]! xs[3]!
  | 3 => .D76 xs[1]! xs[2]! xs[3]!
  | 4 => .D77 xs[1]! xs[2]! xs[3]! xs[4]!
  | 5 => .D158 xs[1]! xs[2]! xs[3]!
  | 6 => .D160 xs[1]! xs[2]! xs[3]!
  | 7 => .D162 xs[1]! xs[2]! xs[3]! xs[4]!
  | 8 => .D230 xs[1]! xs[2]! xs[3]!
  | 9 => .D231 xs[1]! xs[2]! xs[3]! xs[4]!
  | 10 => .D294 xs[1]! xs[2]! xs[3]!
  | _ => .D296 xs[1]! xs[2]! xs[3]! xs[4]!
def fzE : DM.State → List Nat
  | .D7 v0 v1 => [0, v0, v1, 0, 0]
  | .D74 v0 v1 => [1, v0, v1, 0, 0]
  | .D75 v0 v1 v2 => [2, v0, v1, v2, 0]
  | .D76 v0 v1 v2 => [3, v0, v1, v2, 0]
  | .D77 v0 v1 v2 v3 => [4, v0, v1, v2, v3]
  | .D158 v0 v1 v2 => [5, v0, v1, v2, 0]
  | .D160 v0 v1 v2 => [6, v0, v1, v2, 0]
  | .D162 v0 v1 v2 v3 => [7, v0, v1, v2, v3]
  | .D230 v0 v1 v2 => [8, v0, v1, v2, 0]
  | .D231 v0 v1 v2 v3 => [9, v0, v1, v2, v3]
  | .D294 v0 v1 v2 => [10, v0, v1, v2, 0]
  | .D296 v0 v1 v2 v3 => [11, v0, v1, v2, v3]

def fzCfg (xs : List Nat) : Config := enc (fzS xs)
def fzNext (xs : List Nat) : Fz.Res := match DM.next (fzS xs) with | some s => .ok (fzE s) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! < 12 && xs.length == 5
"""
