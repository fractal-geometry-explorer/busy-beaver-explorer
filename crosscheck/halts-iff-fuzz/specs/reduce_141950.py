MACHINE = "1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---"
DIR = "holdouts/1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---/lean"
IMPORTS = ['Reduce']
THEOREM = 'Reduce.lean: not_halts_of_orbit (next_sound on C z y with its step count; only the no-halt direction is proved)'
START = '(0, 0)'
STATE = 'Nat × Nat'
LEAN = r"""
open H141950
def fzCost (s : Nat × Nat) : Nat := mcost s.1 s.2
def fzCfg (s : Nat × Nat) : Config := C s.1 s.2
def fzNext (s : Nat × Nat) : Fz.ResT (Nat × Nat) := match next s.1 s.2 with | some t => .ok t | none => .out
def fzDom (s : Nat × Nat) : Bool := true
"""
