MACHINE = "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---"
RAW_TNF = "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---"   # the frame-A table Family.lean works on (halts_iff maps the machine onto it)
DIR = "holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---/lean"
IMPORTS = ['Family']
THEOREM = 'Family.lean: go_spec, the visit rule at every depth with its exact step count, on the frame-A table, with a perturbed left context'
START = '(false, ([9] : List Nat), ([] : List Bool))'
STATE = 'Bool × List Nat × List Bool'
NO_ORBIT = True
SEEDS = ['(false, [9], [])', '(false, [7, 2], [true])', '(false, [11, 4], [false, true])', '(false, [9, 6, 2], [])',
         '(false, [13, 8, 4], [true, true, false])', '(false, [15, 10, 8, 2], [])', '(false, [21, 14, 10, 6, 2], [true])']
LEAN = r"""
open H156951 H156951.FA
def fzCfg (s : Bool × List Nat × List Bool) : TM.Cfg St :=
  if s.1 then ⟨TM.app s.2.2 TM.blank, TM.cons true (TM.cons false (enc s.2.1)), .E⟩
  else ⟨TM.app s.2.2 TM.blank, TM.cons false (enc s.2.1), .A⟩
def fzNext (s : Bool × List Nat × List Bool) : Fz.ResT (Bool × List Nat × List Bool) :=
  if s.1 then .out else .ok (true, go s.2.1.length s.2.1, s.2.2)
def fzDom (s : Bool × List Nat × List Bool) : Bool := !s.1 && decide (clean s.2.1.length s.2.1)
def fzCost (s : Bool × List Nat × List Bool) : Nat := goT s.2.1.length s.2.1
"""
