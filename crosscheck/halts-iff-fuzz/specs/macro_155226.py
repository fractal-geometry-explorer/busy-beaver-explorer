MACHINE = "1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE"
DIR = "holdouts/" + MACHINE + "/lean"
IMPORTS = ["Macro"]
THEOREM = "Macro.lean: halts_iff_mstep (mstep_sound, mstep_halt for every state)"
START = [3, 0, 1]
LEAN = r"""
open H155226
def fzCfg (xs : List Nat) : Config := enc ⟨xs[0]!, xs[1]!, xs[2]!⟩
def fzNext (xs : List Nat) : Fz.Res :=
  match mstep ⟨xs[0]!, xs[1]!, xs[2]!⟩ with
  | some M => .ok [M.a, M.K, M.j]
  | none => .halt
def fzDom (_ : List Nat) : Bool := true
"""
