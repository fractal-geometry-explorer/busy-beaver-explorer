MACHINE = "1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF"
DIR = "holdouts/1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF/lean"
IMPORTS = ['EventMap']
THEOREM = 'EventMap.lean: visit_sound, visitHalts_sound (no halts-iff: not_halts_of_run only)'
START = '[7, 2]'
STATE = 'List Nat'
LEAN = r"""
open H68273
def fzCfg (s : List Nat) : Config := Lcfg s
def fzNext (s : List Nat) : Fz.ResT (List Nat) :=
  if visitHalts 100000 s then .halt else match visit 100000 s with | some t => .ok t | none => .out
def fzDom (_ : List Nat) : Bool := true
"""
