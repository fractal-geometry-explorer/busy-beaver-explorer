MACHINE = "1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD"
DIR = "holdouts/1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD/lean"
IMPORTS = ['Map']
THEOREM = 'Map.lean: next_sound on Ev n T with its step count (the map behind halts_iff_hybrid)'
START = '(H70770.Tail.one, 0)'
STATE = 'H70770.Tail × Nat'
LEAN = r"""
open H70770
def fzCfg (s : Tail × Nat) : Config := Ev s.2 s.1
def fzNext (s : Tail × Nat) : Fz.ResT (Tail × Nat) := match next s.1 s.2 with | some (T, n, _) => .ok (T, n) | none => .out
def fzDom (_ : Tail × Nat) : Bool := true
def fzCost (s : Tail × Nat) : Nat := match next s.1 s.2 with | some (_, _, c) => c | none => 0
"""
