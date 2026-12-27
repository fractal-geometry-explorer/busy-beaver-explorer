MACHINE = "1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
DIR = "holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean"
IMPORTS = ['Orbit']
THEOREM = 'Orbit.lean: halts_iff (step_rel for every state A a, S a cs, raw)'
START = [0, 103]
LENS = [2, 3, 4, 5, 6]
BOX = 0
LEAN = r"""
open H55875

def fzQ (n : Nat) : St := match n with | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F
def fzQn : St → Nat | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5
def fzRawD (xs : List Nat) : TM.FCfg St :=
  ⟨((xs.drop 2).take xs[1]!).map (· != 0), ((xs.drop 2).drop xs[1]!).map (· != 0), fzQ xs[0]!⟩
def fzRawE (f : TM.FCfg St) : List Nat := fzQn f.st :: f.l.length :: (f.l ++ f.r).map (fun b => if b then 1 else 0)

def fzS (xs : List Nat) : State := match xs[0]! with | 0 => .A xs[1]! | 1 => .S xs[1]! (xs.drop 2) | _ => .raw (fzRawD xs.tail)
def fzE : State → List Nat | .A a => [0, a] | .S a cs => 1 :: a :: cs | .raw f => 2 :: fzRawE f
def fzCfg (xs : List Nat) : Config := match fzS xs with | .A a => AT a | .S a cs => ST a (stk cs) | .raw f => f.toCfg
def fzNext (xs : List Nat) : Fz.Res := match next (fzS xs) with | some s => .ok (fzE s) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! ≤ 1 && xs.length ≥ 2
"""
