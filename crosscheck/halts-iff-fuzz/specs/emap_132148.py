MACHINE = "1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB"
DIR = "holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/lean"
IMPORTS = ['Map']
THEOREM = 'Map.lean: halts_iff (map_step for every (side, n, k))'
START = [1, 3, 0]
LEAN = r"""
open H132148
def fzX (xs : List Nat) : Sd × Nat × Nat := (if xs[0]! == 0 then .A else .D, xs[1]!, xs[2]!)
def fzCfg (xs : List Nat) : Config := enc (fzX xs)
def fzNext (xs : List Nat) : Fz.Res :=
  match emap (fzX xs) with | some (s, n, k) => .ok [if s = .A then 0 else 1, n, k] | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! ≤ 1
"""
