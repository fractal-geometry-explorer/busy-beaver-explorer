MACHINE = "1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD"
DIR = "holdouts/1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD/lean"
IMPORTS = ['DMMap']
THEOREM = "DMMap.lean: deepmind_halts_iff (step_enc for every state of DeepMind's map)"
START = [0, 1, 3, 0, 0]
LEAN = r"""
open H25239
def fzS (xs : List Nat) : DM.State :=
  match xs[0]! with
  | 0 => .E (xs[1]! != 0) xs[2]! xs[3]! xs[4]!
  | _ => .F_even xs[1]! xs[2]! xs[3]! xs[4]!
def fzE : DM.State → List Nat
  | .E v0 v1 v2 v3 => [0, (if v0 then 1 else 0), v1, v2, v3]
  | .F_even v0 v1 v2 v3 => [1, v0, v1, v2, v3]

def fzCfg (xs : List Nat) : Config := enc (fzS xs)
def fzNext (xs : List Nat) : Fz.Res := match DM.next (fzS xs) with | some s => .ok (fzE s) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! < 2 && xs.length == 5
"""
