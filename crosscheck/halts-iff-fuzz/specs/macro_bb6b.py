MACHINE = "1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB"
DIR = "bb6-1RB1RA_1RC1LB/lean"
IMPORTS = ['Macro']
THEOREM = 'Macro.lean: next_sound for the macro step on X ls n cs, with its step count (behind halts_iff_run and the super step)'
START = '(([1] : List Nat), (2 : Nat), ([] : List Nat))'
STATE = 'List Nat × Nat × List Nat'
LEAN = r"""
open BB6b
def fzCfg (s : List Nat × Nat × List Nat) : Config := X s.1 s.2.1 s.2.2
def fzNext (s : List Nat × Nat × List Nat) : Fz.ResT (List Nat × Nat × List Nat) :=
  match next s.1 s.2.1 s.2.2 with | some (.go ls n cs _) => .ok (ls, n, cs) | some (.halt _) => .halt | none => .out
def fzDom (_ : List Nat × Nat × List Nat) : Bool := true
def fzCost (s : List Nat × Nat × List Nat) : Nat :=
  match next s.1 s.2.1 s.2.2 with | some (.go _ _ _ t) => t | some (.halt t) => t | none => 0
"""
