MACHINE = "1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC"
DIR = "holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/lean"
IMPORTS = ['DMMap']
THEOREM = "DMMap.lean: deepmind_halts_iff (step_enc for every state of DeepMind's map)"
START = [0, 2, 0, 0]
LEAN = r"""
open H113170
def fzS (xs : List Nat) : DM.State :=
  match xs[0]! with
  | 0 => .A xs[1]! xs[2]!
  | _ => .B xs[1]! xs[2]! xs[3]!
def fzE : DM.State → List Nat
  | .A v0 v1 => [0, v0, v1, 0]
  | .B v0 v1 v2 => [1, v0, v1, v2]

def fzCfg (xs : List Nat) : Config := enc (fzS xs)
def fzNext (xs : List Nat) : Fz.Res := match DM.next (fzS xs) with | some s => .ok (fzE s) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! < 2 && xs.length == 4
"""
