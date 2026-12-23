MACHINE = "1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD"
DIR = "holdouts/1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD/lean"
IMPORTS = ['Orbit']
THEOREM = 'OrbitCore.lean: nextN_spec and halts_of_isHN on valid nodes of the replay certificate (behind halts_iff_orbit), and Orbit.lean: x0_props'
START = '((0 : Nat), ([35] : List Nat))'
STATE = 'Nat × List Nat'
ORBIT_KMAX = 20000
FULL_CHECK = True
LEAN = r"""
open H100726
def fzValid : List Nat → List Nat → Bool
  | [], [] => true
  | v :: vs, r :: rs => decide (BIG ≤ v) && v % MOD == r % MOD && fzValid vs rs
  | _, _ => false
def fzCfg (s : Nat × List Nat) : Config := ncfg cls s
def fzNext (s : Nat × List Nat) : Fz.ResT (Nat × List Nat) :=
  if isHN cls s then .halt else match nextN cls s with | some y => .ok y | none => .out
def fzDom (s : Nat × List Nat) : Bool := match cls[s.1]? with | some c => fzValid s.2 c.res | none => false
"""
