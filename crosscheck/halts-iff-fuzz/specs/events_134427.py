MACHINE = "1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB"
DIR = "holdouts/1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB/lean"
IMPORTS = ['Events']
THEOREM = 'Events.lean: halts_iff (F: an event, or one machine step, on run-length states)'
START = [0, 0]
LENS = [2, 4, 6, 8, 10]
BOX = 0
LEAN = r"""
open H134427
def fzQ (n : Nat) : St := match n with | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F
def fzQn : St → Nat | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5
def fzPairs : List Nat → H134427.Side
  | g :: b :: r => (g, b) :: fzPairs r
  | _ => []
def fzFlat (s : H134427.Side) : List Nat := s.flatMap fun p => [p.1, p.2]
def fzS (xs : List Nat) : RS := ⟨fzPairs ((xs.drop 2).take (2 * xs[1]!)), fzQ xs[0]!, fzPairs ((xs.drop 2).drop (2 * xs[1]!))⟩
def fzCfg (xs : List Nat) : Config := cfg (fzS xs)
def fzNext (xs : List Nat) : Fz.Res :=
  match F (fzS xs) with | some s => .ok (fzQn s.q :: s.l.length :: fzFlat s.l ++ fzFlat s.r) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! ≤ 5 && xs.length ≥ 2 && 2 * xs[1]! + 2 ≤ xs.length && xs.length % 2 == 0
"""
