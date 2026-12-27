MACHINE = "1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---"
DIR = "holdouts/1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---/lean"
IMPORTS = ['DMMap']
THEOREM = "DMMap.lean: deepmind_halts_iff (step_enc for every state of DeepMind's map)"
START = [0, 0, 0, 2]
LEAN = r"""
open H9516
def fzS (xs : List Nat) : DM.State :=
  match xs[0]! with
  | _ => .C xs[1]! xs[2]! xs[3]!
def fzE : DM.State → List Nat
  | .C v0 v1 v2 => [0, v0, v1, v2]

def fzCfg (xs : List Nat) : Config := enc (fzS xs)
def fzNext (xs : List Nat) : Fz.Res := match DM.next (fzS xs) with | some s => .ok (fzE s) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! < 1 && xs.length == 4
"""
