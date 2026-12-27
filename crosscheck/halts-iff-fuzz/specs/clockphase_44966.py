MACHINE = "1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD"
RAW_TNF = "1LB0RA_1LC---_1LD1LA_1RE1LF_1RC1RE_0LC0LD"   # PhaseMap.lean works on the mirrored table
DIR = "holdouts/1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD/lean"
IMPORTS = ['PhaseMap']
THEOREM = 'PhaseMap.lean: halts_iff through CP.next_lands (tools/lean/TM/ClockPhase.lean). CP.next takes least witnesses by classical choice; fzNext computes the same value by counting P-steps (Piter is monotone, Piter_none_mono), with caps instead of the unbounded searches.'
START = 'fzStart'
STATE = 'List Bool × Nat × List Bool'
ORBIT_KMAX = 400
LEAN = r"""
open H44966B TM
abbrev FzS := List Bool × Nat × List Bool
/-- P-steps from `w`: how many of the first `k` succeed, and the word reached -/
def fzIter : Nat → Nat → List Bool → Nat × List Bool
  | 0, d, w => (d, w)
  | k + 1, d, w => match CP.Pw spec w with | none => (d, w) | some w' => fzIter k (d + 1) w'
def fzNP (a m : Nat) : Nat := 2 ^ (a + m) - 2 ^ a
/-- least `t` with `NP j (t + 1) > N` -/
def fzT (j N : Nat) : Nat → Nat → Nat
  | 0, t => t
  | f + 1, t => if fzNP j (t + 1) > N then t else fzT j N f (t + 1)
def fzOut : CP.Out → Fz.ResT FzS
  | .ts l j w => .ok (l, j, w)
  | .halt => .halt
  | _ => .out
def fzFuel : Nat := 30000000
def fzPCap : Nat := 200000
def fzNext (s : FzS) : Fz.ResT FzS :=
  let (l, j, w) := s
  let z := CP.allZ l
  let n := CP.lz l / spec.g
  let (d, W) := fzIter (if z then fzPCap else fzNP j n) 0 w
  if !z && d == fzNP j n then
    fzOut (CP.xrun spec fzFuel false (l.drop (spec.g * n)) (spec.jc (j + n) ++ W) spec.Y)
  else if z && d == fzPCap then .out
  else
    let t := fzT j d 400 0
    let (d0, _) := fzIter (fzNP j t) 0 w
    if d0 != fzNP j t then .out
    else fzOut (CP.xrun spec fzFuel false (spec.PL ++ (CP.stk spec (j + t) (d - fzNP j t) ++ l.drop (spec.g * (t + 1)))) (spec.PR ++ W) spec.Z)
def fzCfg (s : FzS) := CP.tcfg spec s.1 s.2.1 s.2.2
def fzDom (_ : FzS) : Bool := true
def fzStart : FzS := match CP.xrun spec fzFuel false [] [] .A with | .ts l j w => (l, j, w) | _ => ([], 0, [])
"""
