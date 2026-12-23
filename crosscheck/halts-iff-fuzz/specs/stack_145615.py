MACHINE = "1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---"
RAW_TNF = "1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---"   # the table of Table.lean; this holdout is that table started in D (Twins.lean)
START_CFG = "D - -"
DIR = "holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/lean"
IMPORTS = ['Twins']
THEOREM = 'Stack.lean: phi_sound (the stack map on SC s) and Twins.lean: blankD (the run from blank tape in state D reaches the first stack)'
START = '([(12, 3)] : List (Nat × Nat))'
STATE = 'List (Nat × Nat)'
ORBIT_KMAX = 3000
LEAN = r"""
open H47099
def fzCfg (s : List (Nat × Nat)) : Config := SC s
def fzNext (s : List (Nat × Nat)) : Fz.ResT (List (Nat × Nat)) := match phi s with | some t => .ok t | none => .out
def fzDom (_ : List (Nat × Nat)) : Bool := true
"""
