MACHINE = "1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD"
DIR = "holdouts/1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD/lean"
IMPORTS = ['Orbit']
THEOREM = 'Converse.lean: halts_iff_stuck (phase_sound on PN d M Y; a stuck phase halts)'
START = '(0, 2, 2)'
STATE = 'Nat × Nat × Nat'
LEAN = r"""
open H140108

def fzCfg (s : Nat × Nat × Nat) : Config := PN s.1 s.2.1 s.2.2
def fzNext (s : Nat × Nat × Nat) : Fz.ResT (Nat × Nat × Nat) := match phase s.1 s.2.1 s.2.2 with
  | some t => .ok t
  | none => if s.2.1 == s.1 + 2 && s.2.2 == 2 ^ (s.1 + 1) + 1 then .halt else .out  -- halts_of_famMet: only the family state is proved to halt
def fzDom (s : Nat × Nat × Nat) : Bool := true
"""
