"""The chunk model of 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---: every sweep of the run is one of a finite list of rules.

At the start of a sweep (head at the left end in state C) the tape is a list of *chunks* (word, n): a word followed
by n copies of a = 001.  The first word is the *lead* (empty, or 1010 right after a carry ran into an end), the
others are the separators of the base-4 counter (0, 011, 00, 0101 for the digits 0..3) or, after a block has run
out, a few fused separators (010100, 0110101, 01101, 0101011, 01100, 0000, 010, 01010, 011011, 0111, 0110, 000,
1, 01, 010101, 01010101); the last chunk is usually the end of the tape (01, 011, 01101, 010101) with n = 0.

One sweep: the head runs right over the lead block and over every *carry* chunk (0101 or 01010101, i.e. digits 3,
the list ts; or after an internal end 01 / 010101 a second list us of 0101) to the first other chunk, the *turn*,
changes things there and runs back.  The rules (families):

  L   lead 1010:                    (1010, p+2) R                    -> ('', 2) (011, p+1) R
  T   turn word t:                  ('', p+2) carryA(ts) (t, q+c) R  -> ('', p+3) outA(ts) out_t(q) R
      (t = 010: the lead becomes 1010 and n0 stays p+2: an internal overflow)
  E   carry into an end e:          ('', p+2) carryA(ts) (e, 0)      -> ...
  I   carry over an internal 01:    ('', p+2) carryA(ts) (01, y+1) carryB(us) (t, q+c) R
                                      -> (1010, p+2) outA(ts) ('', y+1) outB(us) out_t(q) R
  J   carry over an internal 010101: same with (010101, y+1) -> ('0', y+2)
  I_end  carry over an internal 01 into the end 01: ('', p+2) carryA(ts) (01, y+1) carryB(us) (01, 0)
                                      -> ('', p+3) outA(ts) (0, y+2) outB(us) (01, 0)   (first needed near 10^5140 steps)

carryA(ts): (0101, x+1) for (0, x), (01010101, x+1) for (k+1, x); outA: (0, x+2) and (0, 1) (0, x+2).
carryB(us): (0101, z+1); outB: (0, z+2).  After a rule, `norm` merges a chunk with no copies into the next one
and an empty word into the block before it.

`python3 model.py lean > ../lean/ModelRules.lean` writes the Lean theorems (every rule by `bbtools.seqtm`, glued
to the chunk lists); `python3 model.py check 1eX` runs the exact accelerated simulator accel2.py and checks every
sweep it simulates against this model (the bulk sweeps are the T rules for 0, 00, 011).
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
sys.set_int_max_str_digits(0)

M = "1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---"
NS = "H175626"

# ------------------------------------------------------------------ the rule table
# turn words: (word, c) -- the turn block is q + c; out_t is the chunk list that replaces (t, q+c), in q
TURN = {
    '0': (1, [('011', 'q')]),
    '00': (1, [('0101', 'q')]),
    '011': (0, [('00', 'q')]),
    '010100': (1, [('0', '1'), ('0101', 'q')]),
    '0110101': (0, [('0', '1'), ('01', 'q')]),
    '01101': (0, [('0', 'q+1')]),
    '0101011': (0, [('0', '1'), ('00', 'q')]),
    '01100': (0, [('0000', 'q')]),
    '0000': (0, [('010', 'q')]),
    '01010': (1, [('0', '1'), ('011', 'q')]),
    '011011': (0, [('0', '1'), ('1', 'q')]),
    '0111': (0, [('', 'q+1')]),
    '0110': (0, [('000', 'q')]),
    '000': (0, [('01', 'q')]),
}
# the turn 010: an internal overflow (rotated left part)
TURN_ROT = {'010': (1, [('011', 'q')])}
# ends: word -> (rotated?, chunks after the left part)
ENDS = {
    '01': (True, [('01', '0')]),
    '011': (False, []),
    '01101': (False, [('0', '1')]),
    '010101': (True, [('0', '1'), ('01', '0')]),
    '': (False, [('01', '0')]),
}
I_TURNS = ['0', '00', '011']
J_TURNS = ['0', '00', '011']


def ev(e, env):
    """'q', 'q+1', '1' -> int"""
    tot = 0
    for part in e.split('+'):
        tot += env[part] if part.isalpha() else int(part)
    return tot


def carry_kind(w):
    return {'0101': 0, '01010101': 1}.get(w)


def outA(ts):
    out = []
    for k, x in ts:
        out += [('0', x + 2)] if k == 0 else [('0', 1), ('0', x + 2)]
    return out


def norm(cs):
    """merge a chunk with no copies into the next chunk, and an empty word into the block before it (as `norm` in
    lean/Model.lean: (w1,n1)::(w2,n2)::r -> norm((w1++w2,n2)::r) if n1 = 0, norm((w1,n1+n2)::r) if w2 = [], else
    (w1,n1) :: norm((w2,n2)::r))"""
    out = []
    cs = list(cs)
    if not cs:
        return out
    cur = cs[0]
    for nxt in cs[1:]:
        if cur[1] == 0:
            cur = (cur[0] + nxt[0], nxt[1])
        elif nxt[0] == '':
            cur = (cur[0], cur[1] + nxt[1])
        else:
            out.append(cur)
            cur = nxt
    out.append(cur)
    return out


def sweep(cs):
    """one sweep of the model (cs normalized); None if no rule applies"""
    if not cs:
        return None
    lead, n0 = cs[0]
    if n0 < 2:
        return None
    p = n0 - 2
    if lead == '1010':
        return [('', 2), ('011', p + 1)] + cs[1:]
    if lead != '':
        return None
    i = 1
    ts = []
    while i < len(cs) and carry_kind(cs[i][0]) is not None and cs[i][1] >= 1:
        ts.append((carry_kind(cs[i][0]), cs[i][1] - 1))
        i += 1
    std = [('', p + 3)] + outA(ts)
    rot = [('1010', p + 2)] + outA(ts)
    if i == len(cs):
        rotd, tail = ENDS['']
        return std + [(w, ev(e, {})) for w, e in tail]
    w, n = cs[i]
    rest = cs[i + 1:]
    if n == 0 and not rest:
        if w not in ENDS:
            return None
        rotd, tail = ENDS[w]
        return (rot if rotd else std) + [(w2, ev(e, {})) for w2, e in tail]
    if w in TURN or w in TURN_ROT:
        c, out = TURN.get(w) or TURN_ROT[w]
        if n < c:
            return None
        env = {'q': n - c}
        return (rot if w in TURN_ROT else std) + [(w2, ev(e, env)) for w2, e in out] + rest
    if w in ('01', '010101') and n >= 1:
        y = n - 1
        j = i + 1
        us = []
        while j < len(cs) and cs[j][0] == '0101' and cs[j][1] >= 1:
            us.append(cs[j][1] - 1)
            j += 1
        if j == len(cs):
            return None
        t, m = cs[j]
        if w == '01' and t == '01' and m == 0 and j + 1 == len(cs):
            return std + [('0', y + 2)] + [('0', z + 2) for z in us] + [('01', 0)]
        turns = I_TURNS if w == '01' else J_TURNS
        if t not in turns:
            return None
        c, out = TURN[t]
        if m < c:
            return None
        env = {'q': m - c}
        mid = [('', y + 1)] if w == '01' else [('0', y + 2)]
        return rot + mid + [('0', z + 2) for z in us] + [(w2, ev(e, env)) for w2, e in out] + cs[j + 1:]
    return None


# ------------------------------------------------------------------ check against accel2.py
def chunks_of(r):
    """accel2's chunk list -> ours"""
    return [(w, 0 if n is None else n) for w, n in r.chunks]


def check(maxexp):
    import accel2
    import collections
    r = accel2.Run()
    lim = 10 ** maxexp
    nsw = 0
    used = collections.Counter()
    while r.steps < lim:
        if r.bulk():
            continue
        before = norm(chunks_of(r))
        if r.overflow_shape():
            r.overflow()
        else:
            r.sweep()
        after = norm(chunks_of(r))
        got = sweep(before)
        if got is None:
            raise SystemExit('no rule for %s at sweep %d' % (before[:8], r.sweeps))
        got = norm(got)
        if got != after:
            raise SystemExit('mismatch at sweep %d:\n %s\n model %s\n run   %s' % (r.sweeps, before[:8], got[:8], after[:8]))
        nsw += 1
        lead = before[0][0]
        i = 1
        while i < len(before) and carry_kind(before[i][0]) is not None and before[i][1] >= 1:
            i += 1
        used[(lead, before[i][0] if i < len(before) else 'END')] += 1
    print('ok: %d simulated sweeps up to 10^%d steps, each one rule of the model' % (nsw, maxexp))
    for k, v in sorted(used.items(), key=lambda x: -x[1]):
        print('  %7d  lead %-5r  turn/carry stops at %r' % (v, k[0], k[1]))


if __name__ == '__main__':
    if sys.argv[1] == 'check':
        check(int(float(sys.argv[2][2:]) if sys.argv[2].startswith('1e') else sys.argv[2]))


# ------------------------------------------------------------------ Lean
SA = "[ 0 1 0 1 0 0 1 (001)^x | 0 1 0 1 0 1 0 1 0 0 1 (001)^x ]^ts"
SB = "[ 0 1 0 1 0 0 1 (001)^z ]^us"


def lw(w):
    """a word as a Lean list"""
    return "[" + ", ".join("true" if ch == "1" else "false" for ch in w) + "]"


def lchunks(chs, env_lean):
    """[(word, expr)] -> Lean list prefix 'a :: b :: ' (expr in q, y, ... as Lean terms)"""
    out = ""
    for w, e in chs:
        out += f"({lw(w)}, {env_lean(e)}) :: "
    return out


def lexpr(e):
    return " + ".join(e.split("+")) if e else "0"


def sp(w):
    return " ".join(w)


def rule_specs():
    """(name, family, start string for seqtm (after the first step), binders, IN, OUT, trailing-zero fix)"""
    from bbtools.machine import Machine
    m = Machine.parse(M)

    def first(lead):
        cells = lead + "001001"
        w, d, q = m.table[2][int(cells[0])]
        return f"0^inf {'ABCDEF'[q]}> 0 {w} {sp(cells[1:])}"

    specs = []
    specs.append(("L", "L", f"{first('1010')} (001)^p R", "(p : Nat) (rest : List Chunk)",
                  f"({lw('1010')}, p + 2) :: rest", f"([], 2) :: ({lw('011')}, p + 1) :: rest", "p (blk rest blank)"))
    names = {}
    for t, (c, out) in list(TURN.items()) + list(TURN_ROT.items()):
        nm = "T_" + (t or "e")
        lead = "rotL" if t in TURN_ROT else "stdL"
        specs.append((nm, "T", f"{first('')} (001)^p {SA} {sp(t)} (001)^q+{c} R",
                      "(p q : Nat) (ts : List (Nat × Nat)) (rest : List Chunk)",
                      f"([], p + 2) :: carryA ts ++ ({lw(t)}, q + {c}) :: rest",
                      f"{lead} p ts ++ {lchunks(out, lexpr)}rest", "p q ts (blk rest blank)"))
        names[t] = nm
    for e, (rotd, tail) in ENDS.items():
        nm = "E_" + (e or "none")
        lead = "rotL" if rotd else "stdL"
        endc = f" ++ [({lw(e)}, 0)]" if e else ""
        endstr = f"{sp(e)} 0^inf" if e else "0^inf"
        specs.append((nm, "E", f"{first('')} (001)^p {SA} {endstr}", "(p : Nat) (ts : List (Nat × Nat))",
                      f"([], p + 2) :: carryA ts{endc or ' ++ []'}", f"{lead} p ts ++ {lchunks(tail, lexpr)}[]", "p ts"))
    for fam, w, mid, turns in (("I", "01", ("", "y+1"), I_TURNS), ("J", "010101", ("0", "y+2"), J_TURNS)):
        for t in turns:
            c, out = TURN[t]
            nm = f"{fam}_{t}"
            specs.append((nm, fam, f"{first('')} (001)^p {SA} {sp(w)} 0 0 1 (001)^y {SB} {sp(t)} (001)^q+{c} R",
                          "(p q y : Nat) (ts : List (Nat × Nat)) (us : List Nat) (rest : List Chunk)",
                          f"([], p + 2) :: carryA ts ++ ({lw(w)}, y + 1) :: carryB us ++ ({lw(t)}, q + {c}) :: rest",
                          f"rotL p ts ++ ({lw(mid[0])}, {lexpr(mid[1])}) :: outB us ++ {lchunks(out, lexpr)}rest",
                          "p q y ts us (blk rest blank)"))
    specs.append(("I_end", "I", f"{first('')} (001)^p {SA} 0 1 0 0 1 (001)^y {SB} 0 1 0^inf",
                  "(p y : Nat) (ts : List (Nat × Nat)) (us : List Nat)",
                  f"([], p + 2) :: carryA ts ++ ({lw('01')}, y + 1) :: carryB us ++ [({lw('01')}, 0)]",
                  f"stdL p ts ++ ({lw('0')}, y + 2) :: outB us ++ [({lw('01')}, 0)]", "p y ts us"))
    return specs


def lean_main():
    from bbtools import seqtm
    from bbtools.machine import Machine
    from bbtools.symtm import Blank
    m = Machine.parse(M)

    def at_left_end(c):
        return c.state == 2 and len(c.left) == 1 and isinstance(c.left[0], Blank) and not c.steps.is_zero()

    lams = []

    def lamify(txt):
        out, i = "", 0
        key = "(fun (p : Nat × Nat) (X : Tape) =>"
        key2 = "(fun (z : Nat) (X : Tape) =>"
        while True:
            js = [j for j in (txt.find(key, i), txt.find(key2, i)) if j >= 0]
            if not js:
                return out + txt[i:]
            j = min(js)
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

    def seqlam(seq, side):
        return lamify(seqtm._fun(seq, side))

    body = []
    glue = []
    roles = {}
    for name, fam, start, binders, IN, OUT, args in rule_specs():
        st = seqtm.parse(start)
        txt, fin, _ = seqtm.prove(m, "s_" + name, st, at_left_end,
                                  doc=f"Rule {name} as the symbolic run finds it (from one step after the sweep start).")
        body.append(lamify(txt))
        # the lambdas of the sequences in the start and the end configuration
        for cfg, which in ((st, "in"), (fin, "out")):
            for tk in cfg.left + cfg.right:
                if isinstance(tk, seqtm.Seq):
                    lname = seqlam(tk, "r")
                    roles.setdefault((which, tk.name, len(tk.alts), "rot" if "0 1 0)" in repr(tk) and False else
                                      repr(tk)), lname)
        trailing = "0 0 0^inf" in repr(fin).split("]^ts")[-1] if "]^ts" in repr(fin) else False
        rot = repr(fin).startswith("0^inf C> 1 0 1 0 0 0 1 0 (010)^p")
        fix = "\n  simp only [cons_false_blank] at h" if trailing else ""
        rw = "\n  rw [rot_eq]" if rot else "\n  rw [rot_eqB]" if name == "I_end" else ""
        glue.append(f"""/-- Rule {name}: one sweep, in the chunk lists of `Model.lean`. -/
theorem g_{name} {binders} :
    ∃ n, 0 < n ∧ steps n (tape ({IN})) = some (tape ({OUT})) := by
  obtain ⟨n, h⟩ := s_{name} {args}{fix}
  refine ⟨1 + n, by omega, ?_⟩
  simp only [tape, stdL, rotL, List.cons_append, List.nil_append, List.append_assoc, blk, carryA_eq, carryB_eq,
    outA_eq, outB_eq]{rw}
  exact steps_seq trans (rfl : steps 1 _ = some _) h
""")
    return lams, roles, body, glue



def lean_file():
    lams, roles, body, glue = lean_main()
    need = {('in', 'ts'): 'lam0', ('out', 'ts'): 'lam1', ('in', 'us'): 'lam4', ('out', 'us'): 'lam5'}
    rot_name = rot_us = None
    for (which, name, nalts, rep), lname in roles.items():
        if which == 'out' and name == 'ts' and '(010)' in rep:
            rot_name = lname
        elif which == 'out' and name == 'us' and '(010)' in rep:
            rot_us = lname
        elif (which, name) in need:
            assert need[(which, name)] == lname, (which, name, rep, lname)
    assert rot_name is not None and rot_us is not None
    out = []
    out.append(f"""import ModelBase

/-! # The sweep rules of {M}, as one-sweep theorems on chunk lists

Generated by `py/model.py lean`; do not edit by hand.  Each rule `s_X` is a run of the symbolic prover
(`tools/py/bbtools/seqtm.py`), from one step after the start of a sweep to the start of the next one, for every value
of the block lengths and every list of carried digits; `g_X` states it on chunk lists: from `tape IN` the machine
reaches `tape OUT` in a positive number of steps.  The tables `turnOut`, `endOut`, `iOut`, `jOut` collect the rules
for `Model.lean`.  The lambdas `lamN` are the block forms of the lists of carried digits (`sq`). -/

namespace {NS}

open TM

set_option linter.unusedSimpArgs false
""")
    for i, l in enumerate(lams):
        typ = "Nat × Nat → Tape → Tape" if l.startswith("(fun (p") else "Nat → Tape → Tape"
        out.append(f"def lam{i} : {typ} :=\n  {l[1:-1]}\n")
    rn = rot_name
    out.append(f"""
/-- The carried digits 3: `(0, x)` is `0101 a^(x+1)`, `(k+1, x)` is `01010101 a^(x+1)` (two digits 3, no block
between). -/
def wA : Nat → List Bool
  | 0 => [false, true, false, true]
  | _ => [false, true, false, true, false, true, false, true]

def carryA (ts : List (Nat × Nat)) : List Chunk := ts.flatMap (fun t => [(wA t.1, t.2 + 1)])

/-- What a carry leaves: `0 a^(x+2)`, or `0 a 0 a^(x+2)`. -/
def outA1 : Nat × Nat → List Chunk
  | (0, x) => [([false], x + 2)]
  | (_, x) => [([false], 1), ([false], x + 2)]

def outA (ts : List (Nat × Nat)) : List Chunk := ts.flatMap outA1

/-- The digits 3 after an internal end: `0101 a^(z+1)`; afterwards `0 a^(z+2)`. -/
def carryB (us : List Nat) : List Chunk := us.flatMap (fun z => [([false, true, false, true], z + 1)])

def outB (us : List Nat) : List Chunk := us.flatMap (fun z => [([false], z + 2)])

/-- The left part after a sweep: the lead block one longer, the carried digits 0. -/
def stdL (p : Nat) (ts : List (Nat × Nat)) : List Chunk := ([], p + 3) :: outA ts

/-- The left part after a carry ran into an end (an overflow, also an internal one): lead `1010`. -/
def rotL (p : Nat) (ts : List (Nat × Nat)) : List Chunk := ([true, false, true, false], p + 2) :: outA ts

def leadOf : Bool → Nat → List (Nat × Nat) → List Chunk
  | true => rotL
  | false => stdL

theorem carryA_eq (ts : List (Nat × Nat)) (rest : List Chunk) (R : Tape) :
    blk (carryA ts ++ rest) R = sq lam0 ts (blk rest R) :=
  blk_flatMap _ _ (fun t X => by rcases t with ⟨_ | k, x⟩ <;> rfl) ts rest R

theorem outA_eq (ts : List (Nat × Nat)) (rest : List Chunk) (R : Tape) :
    blk (outA ts ++ rest) R = sq lam1 ts (blk rest R) :=
  blk_flatMap _ _ (fun t X => by rcases t with ⟨_ | k, x⟩ <;> rfl) ts rest R

theorem carryB_eq (us : List Nat) (rest : List Chunk) (R : Tape) :
    blk (carryB us ++ rest) R = sq lam4 us (blk rest R) :=
  blk_flatMap _ _ (fun _ _ => rfl) us rest R

theorem outB_eq (us : List Nat) (rest : List Chunk) (R : Tape) :
    blk (outB us ++ rest) R = sq lam5 us (blk rest R) :=
  blk_flatMap _ _ (fun _ _ => rfl) us rest R

/-- After an overflow the symbolic run writes the tape one cell out of phase (`(010)^x` for `(001)^x`). -/
theorem rot_el (t : Nat × Nat) (X : Tape) : app [false, true] (lam1 t X) = {rn} t (app [false, true] X) := by
  rcases t with ⟨_ | k, x⟩
  · exact congrArg (app [false, true, false, false, false, true, false])
      (rep_rotate x [false, true] A [false, true, false] rfl X)
  · exact congrArg (app [false, true, false, false, false, true, false, false, false, true, false])
      (rep_rotate x [false, true] A [false, true, false] rfl X)

theorem sq_rot (ts : List (Nat × Nat)) (X : Tape) :
    app [false, true] (sq lam1 ts X) = sq {rn} ts (app [false, true] X) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [sq]; rw [rot_el, ih]

theorem rot_eq (p : Nat) (ts : List (Nat × Nat)) (X : Tape) :
    app [true, false, true, false] (rep (p + 2) A (sq lam1 ts X)) =
      app [true, false, true, false, false, false, true, false]
        (rep p [false, true, false] (sq {rn} ts (app [false, true] X))) := by
  rw [← sq_rot, ← rep_rotate p [false, true] A [false, true, false] rfl]; rfl

/-- The same behind an internal end that a carry crosses on its way to the end of the tape. -/
theorem rot_elB (z : Nat) (X : Tape) : app [false, true] (lam5 z X) = {rot_us} z (app [false, true] X) :=
  congrArg (app [false, true, false, false, false, true, false])
    (rep_rotate z [false, true] A [false, true, false] rfl X)

theorem sq_rotB (us : List Nat) (X : Tape) :
    app [false, true] (sq lam5 us X) = sq {rot_us} us (app [false, true] X) := by
  induction us with
  | nil => rfl
  | cons z us ih => simp only [sq]; rw [rot_elB, ih]

theorem rot_eqB (y : Nat) (us : List Nat) (X : Tape) :
    app [false] (rep (y + 2) A (sq lam5 us X)) =
      app [false, false, false, true, false]
        (rep y [false, true, false] (sq {rot_us} us (app [false, true] X))) := by
  rw [← sq_rotB, ← rep_rotate y [false, true] A [false, true, false] rfl]; rfl
""")
    out += body
    out += glue
    out.append(tables())
    out.append(f"end {NS}\n")
    sys.stdout.write("\n".join(out))


def tables():
    t = []
    # turnOut
    items = [(w, c, o, False) for w, (c, o) in TURN.items()] + [(w, c, o, True) for w, (c, o) in TURN_ROT.items()]
    lines = ["/-- The turn rules: the word where the carry stops and its block -> (lead 1010?, what replaces them). -/",
             "def turnOut (w : List Bool) (n : Nat) : Option (Bool × List Chunk) :="]
    for w, c, o, r in items:
        lst = "[" + ", ".join(f"({lw(w2)}, {lexpr(e)})" for w2, e in o) + "]"
        b = "true" if r else "false"
        if c == 0:
            val = f"some ({b}, {lst.replace('q', 'n')})"
        else:
            val = f"(match n with | q + {c} => some ({b}, {lst}) | _ => none)"
        lines.append(f"  if w = {lw(w)} then {val} else")
    lines.append("  none\n")
    t.append("\n".join(lines))
    pr = ["theorem turnOut_sound {w : List Bool} {n : Nat} {b : Bool} {out : List Chunk}",
          "    (h : turnOut w n = some (b, out)) (p : Nat) (ts : List (Nat × Nat)) (rest : List Chunk) :",
          "    ∃ k, 0 < k ∧ steps k (tape (([], p + 2) :: carryA ts ++ (w, n) :: rest)) =",
          "      some (tape (leadOf b p ts ++ out ++ rest)) := by",
          "  unfold turnOut at h"]
    for i, (w, c, o, r) in enumerate(items):
        ind = "  " * (i + 1)
        pr.append(f"{ind}by_cases e{i} : w = {lw(w)}")
        pr.append(f"{ind}· subst e{i}; simp only [↓reduceIte] at h")
        nm = "g_T_" + w
        if c == 0:
            pr.append(f"{ind}  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h")
            pr.append(f"{ind}  simpa only [leadOf, List.cons_append, List.nil_append, List.singleton_append, List.append_assoc, Nat.add_zero] using {nm} p n ts rest")
        else:
            pr.append(f"{ind}  rcases n with _ | q")
            pr.append(f"{ind}  · cases h")
            pr.append(f"{ind}  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h")
            pr.append(f"{ind}    simpa only [leadOf, List.cons_append, List.nil_append, List.singleton_append, List.append_assoc, Nat.add_zero] using {nm} p q ts rest")
        pr.append(f"{ind}· simp only [e{i}, ↓reduceIte] at h")
    pr.append("  " * (len(items) + 1) + "cases h\n")
    t.append("\n".join(pr))
    # endOut
    ends = [(e, r, tl) for e, (r, tl) in ENDS.items() if e]
    lines = ["/-- The end rules: the carry runs into the end word `w` (the last chunk). -/",
             "def endOut (w : List Bool) : Option (Bool × List Chunk) :="]
    for e, r, tl in ends:
        lst = "[" + ", ".join(f"({lw(w2)}, {lexpr(x)})" for w2, x in tl) + "]"
        lines.append(f"  if w = {lw(e)} then some ({'true' if r else 'false'}, {lst}) else")
    lines.append("  none\n")
    t.append("\n".join(lines))
    pr = ["theorem endOut_sound {w : List Bool} {b : Bool} {out : List Chunk}",
          "    (h : endOut w = some (b, out)) (p : Nat) (ts : List (Nat × Nat)) :",
          "    ∃ k, 0 < k ∧ steps k (tape (([], p + 2) :: carryA ts ++ [(w, 0)])) = some (tape (leadOf b p ts ++ out)) := by",
          "  unfold endOut at h"]
    for i, (e, r, tl) in enumerate(ends):
        ind = "  " * (i + 1)
        pr.append(f"{ind}by_cases e{i} : w = {lw(e)}")
        pr.append(f"{ind}· subst e{i}; simp only [↓reduceIte] at h")
        pr.append(f"{ind}  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h")
        pr.append(f"{ind}  simpa only [leadOf, List.cons_append, List.nil_append, List.singleton_append, List.append_assoc] using g_E_{e} p ts")
        pr.append(f"{ind}· simp only [e{i}, ↓reduceIte] at h")
    pr.append("  " * (len(ends) + 1) + "cases h\n")
    t.append("\n".join(pr))
    # iOut / jOut
    for fam, w, mid, turns in (("I", "01", ("", "y + 1"), I_TURNS), ("J", "010101", ("0", "y + 2"), J_TURNS)):
        fn = fam.lower() + "Out"
        lines = [f"/-- The turn rules after the carry crossed an internal end `{w}`. -/",
                 f"def {fn} (t : List Bool) (n : Nat) : Option (List Chunk) :="]
        for tw in turns:
            c, o = TURN[tw]
            lst = "[" + ", ".join(f"({lw(w2)}, {lexpr(e)})" for w2, e in o) + "]"
            if c == 0:
                val = f"some {lst.replace('q', 'n')}"
            else:
                val = f"(match n with | q + {c} => some {lst} | _ => none)"
            lines.append(f"  if t = {lw(tw)} then {val} else")
        lines.append("  none\n")
        t.append("\n".join(lines))
        pr = [f"theorem {fn}_sound {{t : List Bool}} {{n : Nat}} {{out : List Chunk}} (h : {fn} t n = some out)",
              "    (p y : Nat) (ts : List (Nat × Nat)) (us : List Nat) (rest : List Chunk) :",
              f"    ∃ k, 0 < k ∧ steps k (tape (([], p + 2) :: carryA ts ++ ({lw(w)}, y + 1) :: carryB us ++ (t, n) :: rest)) =",
              f"      some (tape (rotL p ts ++ ({lw(mid[0])}, {mid[1]}) :: outB us ++ out ++ rest)) := by",
              f"  unfold {fn} at h"]
        for i, tw in enumerate(turns):
            c, o = TURN[tw]
            ind = "  " * (i + 1)
            nm = f"g_{fam}_{tw}"
            pr.append(f"{ind}by_cases e{i} : t = {lw(tw)}")
            pr.append(f"{ind}· subst e{i}; simp only [↓reduceIte] at h")
            if c == 0:
                pr.append(f"{ind}  simp only [Option.some.injEq] at h; subst h")
                pr.append(f"{ind}  simpa only [leadOf, List.cons_append, List.nil_append, List.singleton_append, List.append_assoc, Nat.add_zero] using {nm} p n y ts us rest")
            else:
                pr.append(f"{ind}  rcases n with _ | q")
                pr.append(f"{ind}  · cases h")
                pr.append(f"{ind}  · simp only [Option.some.injEq] at h; subst h")
                pr.append(f"{ind}    simpa only [leadOf, List.cons_append, List.nil_append, List.singleton_append, List.append_assoc, Nat.add_zero] using {nm} p q y ts us rest")
            pr.append(f"{ind}· simp only [e{i}, ↓reduceIte] at h")
        pr.append("  " * (len(turns) + 1) + "cases h\n")
        t.append("\n".join(pr))
    return "\n".join(t)


if __name__ == '__main__' and sys.argv[1] == 'lean':
    lean_file()
