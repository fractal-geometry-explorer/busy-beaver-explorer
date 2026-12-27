MACHINE = "1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE"
DIR = "holdouts/1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/lean"
IMPORTS = ['Blocks']
THEOREM = 'Blocks.lean: halts_iff (next_sound, none_halts for every block frame)'
START = [0, 0]
LENS = [2, 3, 4, 5, 6, 7, 8]
BOX = 0
LEAN = r"""
open H105737
def fzQ (n : Nat) : St := match n with | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F
def fzQn : St → Nat | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5
def fzS (xs : List Nat) : BF := ⟨fzQ xs[0]!, (xs.drop 2).take xs[1]!, (xs.drop 2).drop xs[1]!⟩
def fzCfg (xs : List Nat) : Config := (fzS xs).cfg
def fzNext (xs : List Nat) : Fz.Res := match next (fzS xs) with | some f => .ok (fzQn f.q :: f.l.length :: f.l ++ f.r) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! ≤ 5 && xs.length ≥ 2
"""
