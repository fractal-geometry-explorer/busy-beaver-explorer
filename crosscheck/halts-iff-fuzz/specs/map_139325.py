MACHINE = "1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA"
DIR = "holdouts/1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA/lean"
IMPORTS = ['Map']
THEOREM = 'Map.lean: halts_iff (G on every node e fs b rest, s fs m rest)'
START = [1, 0, 3]
LENS = [3, 4, 5, 6, 7, 8]
BOX = 0
LEAN = r"""
open H139325
def fzS (xs : List Nat) : Node :=
  let fs := (xs.drop 2).take xs[1]!
  let r := (xs.drop 2).drop xs[1]!
  if xs[0]! == 0 then .e fs (r.headD 0) r.tail else .s fs (r.headD 0) r.tail
def fzE : Node → List Nat
  | .e fs b rest => 0 :: fs.length :: fs ++ b :: rest
  | .s fs m rest => 1 :: fs.length :: fs ++ m :: rest
def fzCfg (xs : List Nat) : Config := (fzS xs).cfg
def fzNext (xs : List Nat) : Fz.Res := match G (fzS xs) with | some s => .ok (fzE s) | none => .halt
def fzDom (xs : List Nat) : Bool := xs[0]! ≤ 1 && xs[1]! + 3 ≤ xs.length
"""
