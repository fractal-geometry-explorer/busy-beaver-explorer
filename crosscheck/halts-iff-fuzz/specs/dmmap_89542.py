MACHINE = "1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE"
DIR = "holdouts/1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE/lean"
IMPORTS = ['DMMap']
THEOREM = "DMMap.lean: deepmind_halts_iff (step_enc for every state of DeepMind's map)"
START = [0, 2, 0, 1]
LEAN = r"""
open H89542
def fzS (xs : List Nat) : DM.State :=
  match xs[0]! with
  | 0 => .A xs[1]! xs[2]! xs[3]!
  | _ => .Run xs[1]!
def fzE : DM.State → List Nat
  | .A v0 v1 v2 => [0, v0, v1, v2]
  | .Run v0 => [1, v0, 0, 0]

def fzCfg (xs : List Nat) : Config := enc (fzS xs)
def fzNext (xs : List Nat) : Fz.Res := match DM.next (fzS xs) with | some s => .ok (fzE s) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! < 2 && xs.length == 4 && xs[0]! != 1
"""
