MACHINE = "1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA"
DIR = "holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/lean"
IMPORTS = ['Walk']
THEOREM = 'Walk.lean: wstep_good (one step of the base 31/10 walk on cfgW w, w ok) and BlankRun.lean: blank_to_17'
START = '((17 : Nat), (0 : Nat), H66813.Tl.long H66813.Suf.s1 6805)'
STATE = 'H66813.W'
ORBIT_KMAX = 2000
ALTS = ['H66813.Suf.s1', 'H66813.Suf.s2', 'H66813.Suf.s3']
SEEDS = ['(12, 0, H66813.Tl.short H66813.Sh.t1001)', '(12, 1, H66813.Tl.short H66813.Sh.t1001)', '(12, 3, H66813.Tl.short H66813.Sh.t1001)', '(12, 0, H66813.Tl.short H66813.Sh.s0)', '(12, 1, H66813.Tl.short H66813.Sh.s0)', '(12, 3, H66813.Tl.short H66813.Sh.s0)', '(12, 0, H66813.Tl.short H66813.Sh.x3)', '(12, 1, H66813.Tl.short H66813.Sh.x3)', '(12, 3, H66813.Tl.short H66813.Sh.x3)', '(12, 0, H66813.Tl.short H66813.Sh.y0)', '(12, 1, H66813.Tl.short H66813.Sh.y0)', '(12, 3, H66813.Tl.short H66813.Sh.y0)', '(12, 0, H66813.Tl.short H66813.Sh.s2b)', '(12, 1, H66813.Tl.short H66813.Sh.s2b)', '(12, 3, H66813.Tl.short H66813.Sh.s2b)', '(12, 0, H66813.Tl.short H66813.Sh.z1)', '(12, 1, H66813.Tl.short H66813.Sh.z1)', '(12, 3, H66813.Tl.short H66813.Sh.z1)', '(12, 0, H66813.Tl.short H66813.Sh.z2)', '(12, 1, H66813.Tl.short H66813.Sh.z2)', '(12, 3, H66813.Tl.short H66813.Sh.z2)', '(12, 0, H66813.Tl.short H66813.Sh.x4)', '(12, 1, H66813.Tl.short H66813.Sh.x4)', '(12, 3, H66813.Tl.short H66813.Sh.x4)', '(12, 0, H66813.Tl.short H66813.Sh.z3)', '(12, 1, H66813.Tl.short H66813.Sh.z3)', '(12, 3, H66813.Tl.short H66813.Sh.z3)', '(12, 0, H66813.Tl.short H66813.Sh.z4)', '(12, 1, H66813.Tl.short H66813.Sh.z4)', '(12, 3, H66813.Tl.short H66813.Sh.z4)', '(12, 2, H66813.Tl.long H66813.Suf.s1 0)', '(12, 2, H66813.Tl.long H66813.Suf.s1 3)', '(12, 2, H66813.Tl.long H66813.Suf.s1 9)', '(12, 2, H66813.Tl.long H66813.Suf.s1 30)', '(12, 2, H66813.Tl.long H66813.Suf.s2 0)', '(12, 2, H66813.Tl.long H66813.Suf.s2 3)', '(12, 2, H66813.Tl.long H66813.Suf.s2 9)', '(12, 2, H66813.Tl.long H66813.Suf.s2 30)', '(12, 2, H66813.Tl.long H66813.Suf.s3 0)', '(12, 2, H66813.Tl.long H66813.Suf.s3 3)', '(12, 2, H66813.Tl.long H66813.Suf.s3 9)', '(12, 2, H66813.Tl.long H66813.Suf.s3 30)']
LEAN = r"""
open H66813
def fzCfg (s : W) : Config := cfgW s
def fzNext (s : W) : Fz.ResT W := match wstep s with | .go w => .ok w | .halt => .halt | _ => .out
def fzAllowed : Nat → Tl → Bool
  | m, .short .z1 => m == 1 | m, .short .z2 => m == 0 | m, .short .z3 => m == 1 | m, .short .z4 => m == 1
  | m, .short .s0 => m == 1 | _, _ => true
def fzDom (s : W) : Bool := 2 ≤ s.1 && fzAllowed s.2.1 s.2.2
"""
