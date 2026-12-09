"""Write lean/ModelRules.lean: the sweep rules of the chunk model (`xmodel3.py`) proved by the symbolic prover.

    python3 xlean.py ../lean                                  # this machine
    XM=1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB XNS=H110862 XQ=E python3 xlean.py <twin folder>/lean   # its twin
(the twin writes the same tape at every sweep start; only the state after the first step differs.)  ModelBase.lean,
Seq.lean and Model.lean are the same for both machines up to the namespace."""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
from bbtools import seqtm  # noqa: E402
from bbtools.machine import Machine  # noqa: E402
from bbtools.symtm import Blank  # noqa: E402

M = os.environ.get('XM', '1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD')
NS = os.environ.get('XNS', 'H44531')
Q1 = os.environ.get('XQ', 'B')     # the state after the first step D0 of a sweep
SX = "[ 1 1 1 0 1 1 1 0 (111010)^x ]^xs"
T0 = "0^inf 1 B> 1 1 1 0 (111010)^p " + SX + " "

# name, seqtm start (one step after the sweep start), binders, IN, OUT, args of s_X, rotation lemma
RULES = [
    ("Ta", T0 + "1 0 (111010)^y R", "(p y : Nat) (xs : List Nat) (rest : List Chunk)",
     "(Lb, p) :: carry xs ++ (wa, y) :: rest", "shift Lb p xs 0 ((wb, y) :: rest)", "p y xs (blk rest blank)", "rotA"),
    ("Tab", T0 + "1 0 1 1 1 0 (111010)^y R", "(p y : Nat) (xs : List Nat) (rest : List Chunk)",
     "(Lb, p) :: carry xs ++ (wab, y) :: rest", "shift Lb p xs 0 ((wbb, y) :: rest)", "p y xs (blk rest blank)", "rotA"),
    ("Tb", T0 + "1 1 1 0 1 1 1 0 1 0 (111010)^y R", "(p y : Nat) (xs : List Nat) (rest : List Chunk)",
     "(Lb, p) :: carry xs ++ (wb, y + 1) :: rest", "shift Lb p xs 1 ((wab, y) :: rest)", "p y xs (blk rest blank)",
     "rotA"),
    ("BE4", T0 + "1 1 1 0 1 1 1 1 0^inf", "(p : Nat) (xs : List Nat)",
     "(Lb, p) :: carry xs ++ [(wb, 0), (E4, 0)]", "shift Laa p xs 1 [(wa, 0), (E4, 0)]", "p xs", "rotB"),
    ("BE3", T0 + "1 1 1 0 1 1 1 0^inf", "(p : Nat) (xs : List Nat)",
     "(Lb, p) :: carry xs ++ [(wb, 0), (E3, 0)]", "shift Lb p xs 1 [(wa, 0), (E4, 0)]", "p xs", "rotA"),
    ("CE4", T0 + "1 1 1 1 0^inf", "(p : Nat) (xs : List Nat)",
     "(Lb, p) :: carry xs ++ [(E4, 0)]", "shift Lb p xs 0 [(wb, 0), (E1, 0)]", "p xs", "rotA"),
    ("CE1", T0 + "1 0^inf", "(p : Nat) (xs : List Nat)",
     "(Lb, p) :: carry xs ++ [(E1, 0)]", "shift Lb p xs 0 [(E3, 0)]", "p xs", "rotA"),
    ("Laa", "0^inf 1 B> 1 0 1 0 (111010)^p R", "(p : Nat) (rest : List Chunk)",
     "(Laa, p) :: rest", "(L5, p) :: rest", "p (blk rest blank)", None),
    ("L5", "0^inf 1 B> 1 1 1 1 1 0 (111010)^p 1 0 (111010)^y R", "(p y : Nat) (rest : List Chunk)",
     "(L5, p) :: (wa, y) :: rest", "(L0, p + 1) :: (wb, y) :: rest", "p y (blk rest blank)", "rotC"),
    ("L0", "0^inf 1 B> 1 1 1 0 1 0 1 1 1 0 1 0 (111010)^p R", "(p : Nat) (rest : List Chunk)",
     "(L0, p + 2) :: rest", "(Lbb, p + 1) :: rest", "p (blk rest blank)", None),
    ("Lbb", "0^inf 1 B> 1 1 1 0 1 1 1 0 1 1 1 0 1 0 1 1 1 0 1 0 (111010)^p R", "(p : Nat) (rest : List Chunk)",
     "(Lbb, p + 2) :: rest", "(Lb, 1) :: (wab, p + 1) :: rest", "p (blk rest blank)", None),
]


def at_left_end(c):
    return (c.state == 3 and len(c.left) == 1 and isinstance(c.left[0], Blank) and not c.steps.is_zero()
            and len(c.right) > 0 and c.right[0] == 0)


def gen_rules():
    m = Machine.parse(M)
    lams = []
    key = "(fun (x : Nat) (X : Tape) =>"

    def lamify(txt):
        out, i = "", 0
        while True:
            j = txt.find(key, i)
            if j < 0:
                return out + txt[i:]
            d, k = 0, j
            while True:
                if txt[k] == "(":
                    d += 1
                elif txt[k] == ")":
                    d -= 1
                    if d == 0:
                        break
                k += 1
            lam = txt[j:k + 1]
            if lam not in lams:
                lams.append(lam)
            out += txt[i:j] + "lam%d" % lams.index(lam)
            i = k + 1

    body, glue = [], []
    for name, start, binders, IN, OUT, args, rot in RULES:
        start = start.replace("1 B>", f"1 {Q1}>")
        st = seqtm.parse(start)
        txt, fin, _ = seqtm.prove(m, "s_" + name, st, at_left_end,
                                  doc=f"Rule {name} as the symbolic run finds it (from one step after the sweep start).")
        body.append(lamify(txt))
        rw = f"\n  rw [{rot}]" if rot else ""
        glue.append(f"""/-- Rule {name}: one sweep, on chunk lists. -/
theorem g_{name} {binders} :
    ∃ n, 0 < n ∧ steps n (tape ({IN})) = some (tape ({OUT})) := by
  obtain ⟨n, h⟩ := s_{name} {args}
  try simp only [cons_false_blank] at h
  refine ⟨1 + n, by omega, ?_⟩
  simp only [tape, blk, carry_eq, shift_eq, List.cons_append, List.nil_append, List.append_assoc, app_cons, app_nil,
    rep_zero, rep_one, rep_succ, Lb, Laa, L5, L0, Lbb, wa, wb, wab, wbb, E4, E3, E1, BA]{rw}
  exact steps_seq trans (rfl : steps 1 _ = some _) h
""")
    return lams, body, glue


def find(lams, pred):
    for i, l in enumerate(lams):
        if pred(l):
            return "lam%d" % i
    raise KeyError


def rules_file():
    lams, body, glue = gen_rules()
    lin = find(lams, lambda l: "=> cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons false (rep (x) [true, true, true, false, true, false]" in l)
    lor = find(lams, lambda l: "[false, true, false, true, true, true]" in l)
    lor2 = find(lams, lambda l: "[true, false, true, true, true, false]" in l)
    out = [f"""import ModelBase

/-! # The sweep rules of {M}, as one-sweep theorems on chunk lists

Generated by `py/xlean.py`; do not edit by hand.  Each rule `s_X` is a run of the symbolic prover
(`tools/py/bbtools/seqtm.py`) from one step after the start of a sweep to the start of the next one, for every value
of the block lengths and every list of carried digits 3; `g_X` states it on chunk lists: from `tape IN` the machine
reaches `tape OUT` in a positive number of steps.  The lambdas `lamN` are the block forms of the lists of carried
digits (`sq`). -/

namespace {NS}

open TM

set_option linter.unusedSimpArgs false
"""]
    for i, l in enumerate(lams):
        out.append(f"def lam{i} : Nat → Tape → Tape :=\n  {l[1:-1]}\n")
    out.append(f"""
/-- The carried digits 3: a chunk `bb (ba)^x` for each `x` in the list. -/
def carry (xs : List Nat) : List Chunk := xs.flatMap (fun x => [(wbb, x)])

theorem carry_eq (xs : List Nat) (rest : List Chunk) (R : Tape) :
    blk (carry xs ++ rest) R = sq {lin} xs (blk rest R) :=
  blk_flatMap _ _ (fun _ _ => rfl) xs rest R

/-- What a carried digit leaves, one pair moved to the block before it: `ba a (ba)^x`. -/
def lamU (x : Nat) (X : Tape) : Tape :=
  cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false
    (rep x [true, true, true, false, true, false] X))))))))

/-- The left part after a sweep: the lead word `w`, its block and every carried block one longer (the block before
each carried digit gains the pair), except that the last carried block (or the lead block, with no carry) gains `d`
(1 when the digit where the carry stops moves a pair, 0 otherwise). -/
def shift (w : List Bool) (p : Nat) : List Nat → Nat → List Chunk → List Chunk
  | [], d, rest => (w, p + d) :: rest
  | x :: xs, d, rest => (w, p + 1) :: shift wa x xs d rest

theorem rep_one (w : List Bool) (s : Tape) : rep 1 w s = app w s := rfl

theorem shift_eq (w : List Bool) (p : Nat) (xs : List Nat) (d : Nat) (rest : List Chunk) (R : Tape) :
    blk (shift w p xs d rest) R =
      app w (rep p [true, true, true, false, true, false] (sq lamU xs (rep d [true, true, true, false, true, false] (blk rest R)))) := by
  induction xs generalizing w p with
  | nil => simp only [shift, blk, sq, rep_add, BA]
  | cons x xs ih =>
    simp only [shift, blk, ih, sq, BA]
    rw [← rep_app_comm]
    rfl

/-- After a sweep the symbolic run writes the tape out of phase: `111 (010111)^p` for `(111010)^p 111`. -/
theorem rotA_el (x : Nat) (Y : Tape) :
    lamU x (cons true (cons true (cons true Y))) = cons true (cons true (cons true ({lor} x Y))) := by
  have e := rep_rotate x [true, true, true] [false, true, false, true, true, true] [true, true, true, false, true, false] rfl Y
  simp only [app_cons, app_nil] at e
  simp only [lamU, {lor}]
  rw [← e]

theorem rotA_sq (xs : List Nat) (Y : Tape) :
    sq lamU xs (cons true (cons true (cons true Y))) = cons true (cons true (cons true (sq {lor} xs Y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sq]; rw [ih, rotA_el]

theorem rotA (p : Nat) (xs : List Nat) (Y : Tape) :
    rep p [true, true, true, false, true, false] (sq lamU xs (cons true (cons true (cons true Y)))) =
      cons true (cons true (cons true (rep p [false, true, false, true, true, true] (sq {lor} xs Y)))) := by
  have e := rep_rotate p [true, true, true] [false, true, false, true, true, true] [true, true, true, false, true, false] rfl (sq {lor} xs Y)
  simp only [app_cons, app_nil] at e
  rw [rotA_sq, ← e]

/-- After an overflow: `1110 (101110)^p` for `(111010)^p 1110`. -/
theorem rotB_el (x : Nat) (Y : Tape) :
    lamU x (cons true (cons true (cons true (cons false Y)))) =
      cons true (cons true (cons true (cons false ({lor2} x Y)))) := by
  have e := rep_rotate x [true, true, true, false] [true, false, true, true, true, false] [true, true, true, false, true, false] rfl Y
  simp only [app_cons, app_nil] at e
  simp only [lamU, {lor2}]
  rw [← e]

theorem rotB_sq (xs : List Nat) (Y : Tape) :
    sq lamU xs (cons true (cons true (cons true (cons false Y)))) =
      cons true (cons true (cons true (cons false (sq {lor2} xs Y)))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sq]; rw [ih, rotB_el]

theorem rotB (p : Nat) (xs : List Nat) (Y : Tape) :
    rep p [true, true, true, false, true, false] (sq lamU xs (cons true (cons true (cons true (cons false Y))))) =
      cons true (cons true (cons true (cons false (rep p [true, false, true, true, true, false] (sq {lor2} xs Y))))) := by
  have e := rep_rotate p [true, true, true, false] [true, false, true, true, true, false] [true, true, true, false, true, false] rfl (sq {lor2} xs Y)
  simp only [app_cons, app_nil] at e
  rw [rotB_sq, ← e]

theorem rotC (p : Nat) (Y : Tape) :
    rep p [true, true, true, false, true, false] (cons true (cons true (cons true (cons false Y)))) =
      cons true (cons true (cons true (cons false (rep p [true, false, true, true, true, false] Y)))) := by
  have e := rep_rotate p [true, true, true, false] [true, false, true, true, true, false] [true, true, true, false, true, false] rfl Y
  simp only [app_cons, app_nil] at e
  rw [← e]
""")
    out += body
    out += glue
    out.append(f"end {NS}\n")
    return "\n".join(out)


if __name__ == "__main__":
    d = sys.argv[1]
    open(os.path.join(d, "ModelRules.lean"), "w").write(rules_file())
