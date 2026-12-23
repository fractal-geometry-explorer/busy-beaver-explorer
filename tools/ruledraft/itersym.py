#!/usr/bin/env python3
"""Symbolic runs with inner loops iterated (for `cover.py`).

`bbtools.symtm` crosses a repeated word with a shift rule.  An *inner loop* is one level up: the head goes back and
forth between two places in the tape, and every round trip changes some exponents by constants (one block shrinks by
4, another grows by 3, ...).  The number of round trips grows with the tape, so no run of single steps and shift
rules covers it for every exponent.  Here the run notices that its configuration has come back to the same shape
with exponents shifted by constants, proves that one round as a lemma for all exponents (`<name>_cyc<i>`, by
`symtm.prove`), proves `k` rounds by induction on `k` (`<name>_iter<i>`, with the step count `<name>_time<i>`
defined by recursion) and applies it with `k` as large as the shrinking block allows.

Shapes are compared in a normal form: literal stretches of four or more copies of a short word are written as
repeats, a literal copy next to a repeat of its word is taken into it, and repeats of one word side by side are
merged (`Tidy` moves, no steps; in Lean `rfl` and `TM.rep_add`).

    run(machine, cfg, stop, env)   ->  final Config, trace, lemmas
    prove(machine, name, start, env, steps)  ->  Lean text (lemmas and theorem), final Config, step data
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "py")))
from bbtools import symtm  # noqa: E402
from bbtools.symtm import Blank, Config, Ctx, Lin, NeedSplit, Rep, lin  # noqa: E402

MAX_MIN = 12       # the largest constant part tried for an exponent of a round lemma


class IterFail(Exception):
    pass


def shape(cfg):
    f = lambda t: ("r", t.word) if isinstance(t, Rep) else t
    return (cfg.state, tuple(f(t) for t in cfg.left), tuple(f(t) for t in cfg.right))


def exps(cfg):
    return [t.n for t in cfg.left + cfg.right if isinstance(t, Rep)]


def with_exps(cfg, es):
    """The configuration with its repeats' exponents replaced, in order (left tokens, then right)."""
    it = iter(es)
    f = lambda t: Rep(t.word, lin(next(it))) if isinstance(t, Rep) else t
    left = [f(t) for t in cfg.left]
    right = [f(t) for t in cfg.right]
    return Config(left, cfg.state, right, cfg.steps)


# ---------------------------------------------------------------- normal form
FOLD = 4    # a literal stretch of at least this many copies of a word of up to 3 cells is written as a repeat


class Tidy:
    """A re-bracketing with no step.  kind "def": literal cells written as repeats with a constant count (true by
    unfolding `rep`); kind "merge": two repeats of one word side by side become one (`TM.rep_add`)."""

    def __init__(self, kind, args=None):
        self.kind, self.args = kind, args

    def lean(self, i, a, b):
        lines = [f"  have h{i} : steps 0 {symtm.cfg_term(a)} = some {symtm.cfg_term(b)} := by"]
        pre = []

        def fact(l, r):
            pre.append(f"  have a{i}_{len(pre)} : ({l} : Nat) = {r} := by omega")
            return f"a{i}_{len(pre) - 1}"
        if self.kind == "def":
            lines.append("    rfl")
            return lines, "0", pre
        if self.kind == "group":
            side, P, rem, name = self.args
            if side == "r":
                r, r2 = a.right[0], b.right[0]
                rest = symtm.right_term(a.right[1:])
                w, W = symtm._word(r.word), symtm._word(r2.word)
                ta, tb = symtm.right_term(a.right), symtm.right_term(b.right)
            else:
                r, r2 = a.left[-1], b.left[-1]
                rest = symtm.left_term(a.left[:-1])
                w, W = symtm._word(tuple(reversed(r.word))), symtm._word(tuple(reversed(r2.word)))
                ta, tb = symtm.left_term(a.left), symtm.left_term(b.left)
            n2 = r2.n.lean()
            lines.append(f"    have e1 : rep ({r.n.lean()}) {w} ({rest}) = rep (({n2}) * {P} + {rem}) {w} ({rest}) :=")
            lines.append(f"      congrArg (fun n => rep n {w} ({rest})) {fact(r.n.lean(), f'({n2}) * {P} + {rem}')}")
            lines.append(f"    have e : {ta} = {tb} :=")
            lines.append(f"      e1.trans ((rep_add (({n2}) * {P}) {rem} {w} ({rest})).trans")
            lines.append(f"        ({name}_rep_pow (W := {W}) (w := {w}) (p := {P}) (fun _ => rfl) ({n2}) (rep {rem} {w} ({rest}))).symm)")
            lines.append("    simp only [steps_zero, e]")
            return lines, "0", pre
        if self.kind == "rot":
            side, idx, k = self.args
            toks = a.left if side == "l" else a.right
            r = toks[idx]
            T = r.word if side == "r" else tuple(reversed(r.word))
            U, V = T[:k], T[k:]
            if side == "l":
                rest, outer = symtm.left_term(toks[:idx]), _left_onto("t", toks[idx + 1:])
            else:
                rest, outer = symtm.right_term(toks[idx + 1:]), _right_onto("t", toks[:idx])
            m = (r.n - 1).lean()
            consU = symtm._cons(U, "t")
            lines.append(f"    have e1 : rep ({r.n.lean()}) {symtm._word(T)} ({rest}) = rep (({m}) + 1) {symtm._word(T)} ({rest}) :=")
            lines.append(f"      congrArg (fun n => rep n {symtm._word(T)} ({rest})) {fact(r.n.lean(), f'({m}) + 1')}")
            lines.append(f"    have e : rep ({r.n.lean()}) {symtm._word(T)} ({rest}) = {symtm._cons(U, f'rep ({m}) {symtm._word(V + U)} ({symtm._cons(V, rest)[1:-1]})')[1:-1] if U else ''} :=")
            lines.append(f"      e1.trans (congrArg (fun t => {consU}) (rep_rotate ({m}) {symtm._word(V)} {symtm._word(T)} {symtm._word(V + U)} rfl ({rest})))")
            ta = symtm.left_term(a.left) if side == "l" else symtm.right_term(a.right)
            tb = symtm.left_term(b.left) if side == "l" else symtm.right_term(b.right)
            lines.append(f"    have e2 : {ta} = {tb} := congrArg (fun t => {outer}) e")
            lines.append("    simp only [steps_zero, e2]")
            return lines, "0", pre
        if self.kind == "root":
            side, idx, name = self.args
            toks = a.left if side == "l" else a.right
            r = toks[idx]
            w0, P = root(r.word)
            if side == "l":
                rest, outer = symtm.left_term(toks[:idx]), _left_onto("t", toks[idx + 1:])
                W, w = symtm._word(tuple(reversed(r.word))), symtm._word(tuple(reversed(w0)))
            else:
                rest, outer = symtm.right_term(toks[idx + 1:]), _right_onto("t", toks[:idx])
                W, w = symtm._word(r.word), symtm._word(w0)
            lines.append(f"    have e : rep ({r.n.lean()}) {W} ({rest}) = rep ({(P * r.n).lean()}) {w} ({rest}) :=")
            lines.append(f"      ({name}_rep_pow (W := {W}) (w := {w}) (p := {P}) (fun _ => rfl) ({r.n.lean()}) ({rest})).trans")
            lines.append(f"        (congrArg (fun n => rep n {w} ({rest})) {fact(f'({r.n.lean()}) * {P}', (P * r.n).lean())})")
            ta = symtm.left_term(a.left) if side == "l" else symtm.right_term(a.right)
            tb = symtm.left_term(b.left) if side == "l" else symtm.right_term(b.right)
            lines.append(f"    have e2 : {ta} = {tb} := congrArg (fun t => {outer}) e")
            lines.append("    simp only [steps_zero, e2]")
            return lines, "0", pre
        side, idx = self.args
        toks = a.left if side == "l" else a.right
        if side == "l":     # tokens idx, idx+1; idx+1 is nearer the head: rep y w (rep x w rest)
            x, y, w = toks[idx].n, toks[idx + 1].n, tuple(reversed(toks[idx].word))
            rest = symtm.left_term(toks[:idx])
            outer = _left_onto("t", toks[idx + 2:])
            near, far = y, x
        else:               # idx is nearer the head: rep x w (rep y w rest)
            x, y, w = toks[idx].n, toks[idx + 1].n, toks[idx].word
            rest = symtm.right_term(toks[idx + 2:])
            outer = _right_onto("t", toks[:idx])
            near, far = x, y
        W = symtm._word(w)
        lines.append(f"    have e : rep ({near.lean()}) {W} (rep ({far.lean()}) {W} ({rest})) = rep ({(x + y).lean()}) {W} ({rest}) :=")
        lines.append(f"      (rep_add ({near.lean()}) ({far.lean()}) {W} ({rest})).symm.trans")
        lines.append(f"        (congrArg (fun n => rep n {W} ({rest})) {fact(f'({near.lean()}) + ({far.lean()})', (x + y).lean())})")
        ta = symtm.left_term(a.left) if side == "l" else symtm.right_term(a.right)
        tb = symtm.left_term(b.left) if side == "l" else symtm.right_term(b.right)
        lines.append(f"    have e2 : {ta} = {tb} := congrArg (fun t => {outer}) e")
        lines.append("    simp only [steps_zero, e2]")
        return lines, "0", pre


def _left_onto(acc, tks):
    for t in tks:
        if isinstance(t, int):
            acc = f"cons {symtm.B[t]} ({acc})"
        elif not t.n.is_zero():
            acc = f"rep ({t.n.lean()}) {symtm._word(tuple(reversed(t.word)))} ({acc})"
    return acc


def _right_onto(acc, tks):
    for t in reversed(tks):
        if isinstance(t, int):
            acc = f"cons {symtm.B[t]} ({acc})"
        elif not t.n.is_zero():
            acc = f"rep ({t.n.lean()}) {symtm._word(t.word)} ({acc})"
    return acc


def root(w):
    """(primitive word, power)."""
    n = len(w)
    for p in range(1, n + 1):
        if n % p == 0 and w[:p] * (n // p) == w:
            return w[:p], n // p


def rep_pow_lemma(name):
    return (f"theorem {name}_rep_pow {{W w : List Bool}} {{p : Nat}} (h : ∀ s : Tape, app W s = rep p w s) (n : Nat) "
            f"(s : Tape) :\n    rep n W s = rep (n * p) w s := by\n  induction n with\n  | zero => simp\n"
            f"  | succ n ih =>\n    rw [rep_succ, ih, h, ← rep_add]\n    congr 1\n    rw [Nat.succ_mul, Nat.add_comm]\n")


def is_canon(word, side):
    T = word if side == "r" else tuple(reversed(word))
    return root(word)[1] == 1 and _least_rot(T) == 0


def _fold(seq, side):
    """Literal stretches as repeats (constant counts), and a literal copy next to a repeat of the same word as a
    repeat of count 1.  All of it is true by unfolding."""
    out, i, n = [], 0, len(seq)
    while i < n:
        if not isinstance(seq[i], int):
            out.append(seq[i])
            i += 1
            continue
        best = None
        for p in (1, 2, 3):
            w = seq[i:i + p]
            if len(w) < p or not all(isinstance(x, int) for x in w) or (p > 1 and len(set(w)) == 1):
                continue
            k = 1
            while seq[i + k * p:i + (k + 1) * p] == w:
                k += 1
            if k >= FOLD and (best is None or k * p > best[0] * best[1]):
                best = (k, p)
        if best:
            k, p = best
            out.append(Rep(tuple(seq[i:i + p]), lin(k)))
            i += k * p
        else:
            out.append(seq[i])
            i += 1
    changed = True
    while changed:
        changed = False
        for j, t in enumerate(out):
            if not isinstance(t, Rep) or t.n.is_zero() or not is_canon(t.word, side):
                continue
            L = len(t.word)
            if j >= L and tuple(out[j - L:j]) == t.word:
                out[j - L:j] = [Rep(t.word, lin(1))]
                changed = True
                break
            if tuple(out[j + 1:j + 1 + L]) == t.word:
                out[j + 1:j + 1 + L] = [Rep(t.word, lin(1))]
                changed = True
                break
    return out


def _least_rot(T):
    """j with T[j:] + T[:j] the least rotation of T."""
    return min(range(len(T)), key=lambda j: T[j:] + T[:j])


def nf_moves(cfg, name="rule"):
    """The moves that bring cfg to normal form: [(Tidy, config after)].  cfg is not changed.  Normal form: every
    repeat has a primitive word in its least rotation (as read from the head), literal stretches are folded, and
    repeats of one word side by side are merged."""
    moves = []
    c = cfg.copy()

    def put(side, new, t):
        nonlocal c
        c = Config(new if side == "l" else c.left, c.state, new if side == "r" else c.right, c.steps)
        moves.append((t, c))

    for _ in range(200):
        done = True
        for side, toks in (("l", c.left), ("r", c.right)):
            j = next((j for j, t in enumerate(toks) if isinstance(t, Rep) and not t.n.is_zero() and root(t.word)[1] > 1), None)
            if j is not None:
                w0, P = root(toks[j].word)
                put(side, toks[:j] + [Rep(w0, P * toks[j].n)] + toks[j + 1:], Tidy("root", (side, j, name)))
                done = False
                break
        if not done:
            continue
        l0 = [t for t in c.left if not (isinstance(t, Rep) and t.n.is_zero())]
        r0 = [t for t in c.right if not (isinstance(t, Rep) and t.n.is_zero())]
        l2, r2 = _fold(l0, "l"), _fold(r0, "r")
        if l2 != c.left or r2 != c.right:
            c = Config(l2, c.state, r2, c.steps)
            moves.append((Tidy("def"), c))
            continue
        for side, toks in (("l", c.left), ("r", c.right)):
            for j, t in enumerate(toks):
                if not isinstance(t, Rep) or not t.n.surely_ge(1):
                    continue
                T = t.word if side == "r" else tuple(reversed(t.word))      # as read from the head
                k = _least_rot(T)
                if k == 0:
                    continue
                U, V = T[:k], T[k:]
                mid = Rep(V + U if side == "r" else tuple(reversed(V + U)), t.n - 1)
                if side == "r":
                    new = toks[:j] + list(U) + [mid] + list(V) + toks[j + 1:]
                else:
                    new = toks[:j] + list(reversed(V)) + [mid] + list(reversed(U)) + toks[j + 1:]
                put(side, new, Tidy("rot", (side, j, k)))
                done = False
                break
            if not done:
                break
        if not done:
            continue
        for side, toks in (("l", c.left), ("r", c.right)):
            j = next((j for j in range(len(toks) - 1) if isinstance(toks[j], Rep) and isinstance(toks[j + 1], Rep)
                      and toks[j].word == toks[j + 1].word), None)
            if j is not None:
                put(side, toks[:j] + [Rep(toks[j].word, toks[j].n + toks[j + 1].n)] + toks[j + 2:], Tidy("merge", (side, j)))
                done = False
                break
        if done:
            return moves
    raise IterFail("normal form does not settle")


def nf(cfg, name="rule"):
    mv = nf_moves(cfg, name)
    return mv[-1][1] if mv else cfg


def to_nf(cfg, trace, name="rule"):
    """Bring cfg (in place) to normal form, recording the moves."""
    cur = cfg.copy()
    for t, after in nf_moves(cfg, name):
        trace.append(("ext", cur, after.copy(), t))
        cur = after
    cfg.left, cfg.right = list(cur.left), list(cur.right)


# ---------------------------------------------------------------- runs
class NeedCouple(Exception):
    """(u, v, a): the block of variable u has to hold a·v more copies (v counts the rounds of a loop that takes
    copies from that block)."""


class NeedGroup(Exception):
    """A repeat at the head could be crossed p copies at a time, but its count is not known to be a multiple."""


def _group(m, cfg, trace, name):
    """The repeat at the head (primitive word, no shift rule) as a repeat of p copies at a time, if a shift rule
    crosses those.  One Tidy move; the remainder copies go to the far side as literals."""
    for side in ("r", "l"):
        toks = cfg.right if side == "r" else cfg.left
        if not toks:
            continue
        r = toks[0] if side == "r" else toks[-1]
        if not isinstance(r, Rep) or r.n.is_zero():
            continue
        for p in range(2, 13):
            if len(r.word) * p > 36:
                break
            c2 = cfg.copy()
            g = Rep(r.word * p, lin("g_"))
            if side == "r":
                c2.right[0] = g
            else:
                c2.left[-1] = g
            x = symtm.try_cross(m, c2)
            if x is None or x.w != r.word * p or x.d != side:
                continue
            if any(a % p for a in r.n.c.values()):
                raise NeedGroup(r, p)
            n2 = Lin(r.n.k // p, {v: a // p for v, a in r.n.c.items()})
            rem = r.n.k % p
            if n2.k >= 1 and n2.vars():      # keep one group as cells: a visit to the end cell must not be
                n2, rem = n2 - 1, rem + p    # jumped over by the shift rule
            if n2.is_zero():
                break
            before = cfg.copy()
            lits = list(r.word) * rem
            if side == "r":
                cfg.right[0:1] = [Rep(r.word * p, n2)] + lits
            else:
                cfg.left[-1:] = lits + [Rep(r.word * p, n2)]
            trace.append(("ext", before, cfg.copy(), Tidy("group", (side, p, rem, name))))
            return True
    return False


def plain_moves(m, cfg, trace, name="rule"):
    """One move: a shift rule (after a rotation or a regrouping if that helps) or a step."""
    before = cfg.copy()
    x = symtm.try_cross(m, cfg)
    if x is None:
        c2 = cfg.copy()
        rot = symtm.try_rotate(c2)
        if rot is not None:
            mid = c2.copy()
            x = symtm.try_cross(m, c2)
            if x is not None:
                cfg.left, cfg.right, cfg.steps = c2.left, c2.right, c2.steps
                trace.append(("rot", before, mid, rot))
                trace.append(("cross", mid, cfg.copy(), x))
                return
    if x is None:
        if _group(m, cfg, trace, name):
            return
        symtm.step(m, cfg)
        trace.append(("step", before, cfg.copy()))
    else:
        trace.append(("cross", before, cfg.copy(), x))


class Loop:
    """An inner loop applied: the round lemma, its iteration and how they were instantiated."""

    def lean(self, i, a, b):
        lines, pre = self.lines(i, a, b)
        return lines, self.count, pre


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


class Runner:
    def __init__(self, m, name="rule", log=None):
        self.m, self.name = m, name
        self.lemmas = []        # Lean text of round and iteration lemmas, in order
        self.loops = []         # applied loops: dicts for the step count
        self.cache = {}
        self.log = log or (lambda *a: None)

    # one round, for all exponents -------------------------------------------------------------
    def round_lemma(self, A, d, n_moves, vals, mult):
        """Round lemma from the shape of A (normal form) with shifts d.  Exponent t is p_t * x_t + c_t; `vals`:
        the observed exponents (c_t is taken in their residue class mod p_t).  Returns a dict."""
        eA = exps(A)
        nt = len(eA)
        idx = len(self.lemmas) + 1
        names = [None if (d[t] == 0 and eA[t].is_const()) else "x%d" % t for t in range(nt)]
        p = [mult[t] if mult[t] and d[t] % mult[t] == 0 else 1 for t in range(nt)]
        c = [max(0, -d[t]) + 1 for t in range(nt)]
        for t in range(nt):
            while (c[t] - vals[t]) % p[t]:
                c[t] += 1
        for _ in range(80):
            es = [eA[t] if names[t] is None else Lin(c[t], {names[t]: p[t]}) for t in range(nt)]
            S = with_exps(A, es)
            S.steps = lin(0)
            E = with_exps(A, [es[t] + d[t] for t in range(nt)])
            cfg, trace = S.copy(), []
            try:
                for _ in range(n_moves + 20):
                    plain_moves(self.m, cfg, trace, self.name)
                    C = nf(cfg)
                    if shape(C) == shape(E) and exps(C) == exps(E):
                        to_nf(cfg, trace, self.name)
                        break
                else:
                    self.log("  round from", S, "\n   wanted", E, "\n   got   ", nf(cfg), "p", p, "c", c)
                    raise IterFail("the round does not close for general exponents")
            except (NeedSplit, NeedGroup) as e:
                r = e.args[0]
                vs = [t for t in range(nt) if names[t] and names[t] in r.n.vars()]
                if not vs:
                    raise IterFail("round lemma: %s on a constant block %s" % (type(e).__name__, r))
                t = vs[0]
                if isinstance(e, NeedGroup):
                    q = e.args[1]
                    p[t] = p[t] * q // _gcd(p[t], q)
                    if d[t] % p[t] or p[t] > 36:
                        raise IterFail("round lemma: block %d moves by %d but is crossed %d at a time" % (t, d[t], p[t]))
                    c[t] = max(0, -d[t]) + 1
                else:
                    c[t] += 1
                while (c[t] - vals[t]) % p[t]:
                    c[t] += 1
                if c[t] > MAX_MIN * p[t] + max(0, -d[t]):
                    raise IterFail("round lemma: NeedSplit %s" % (r,))
                continue
            except (symtm.TouchContext, symtm.Halted) as e:
                raise IterFail("round lemma: %s" % type(e).__name__)
            if any(a < 0 for a in cfg.steps.c.values()):
                raise IterFail("negative step coefficient in a round")
            nm = "%s_cyc%d" % (self.name, idx)
            th = symtm.prove_trace(nm, S, cfg, trace, doc="One round of inner loop %d." % idx)
            return {"S": S, "names": names, "c": c, "p": p, "d": d, "s": cfg.steps, "cyc": th, "idx": idx}
        raise IterFail("round lemma: no constants found")

    def iter_lemma(self, R):
        """`k` rounds by induction: the Lean text."""
        S, names, c, p, d, s, idx = R["S"], R["names"], R["c"], R["p"], R["d"], R["s"], R["idx"]
        nt, N = len(names), self.name
        x = {t: names[t] for t in range(nt) if names[t]}
        dl = {t: d[t] // p[t] for t in x}          # shift per round in units of x
        dec = [t for t in x if dl[t] < 0]
        inc = [t for t in x if dl[t] > 0]
        ctxs = []
        for y in S.contexts():
            if y not in ctxs:
                ctxs.append(y)
        ctx_b = (" (%s : Tape)" % " ".join(ctxs)) if ctxs else ""
        ctx_a = (" " + " ".join(ctxs)) if ctxs else ""
        ex = lambda t, sub, const=None: exp_text(p[t], c[t] if const is None else const, sub)

        def cfg_with(sub):
            eS = exps(S)
            T = with_exps(S, [eS[t] if names[t] is None else Lin(c[t], {"ZZ%dZZ" % t: p[t]}) for t in range(nt)])
            txt = symtm.cfg_term(T)
            for t in x:
                txt = txt.replace("ZZ%dZZ" % t, "(%s)" % sub[t])
            return txt

        def s_with(sub):
            txt = Lin(s.k, {"ZZ%sZZ" % v[1:]: a for v, a in s.c.items()}).lean()
            for t in x:
                txt = txt.replace("ZZ%dZZ" % t, "(%s)" % sub[t])
            return txt

        start = lambda k: {t: ("%s + %d * %s" % (x[t], -dl[t], k) if t in dec else x[t]) for t in x}
        end = lambda k: {t: ("%s + %d * %s" % (x[t], dl[t], k) if t in inc else x[t]) for t in x}
        first = start("(k + 1)")
        ih_args = {t: ("%s + %d" % (x[t], dl[t]) if t in inc else x[t]) for t in x}
        tname, iname, cname = "%s_time%d" % (N, idx), "%s_iter%d" % (N, idx), "%s_cyc%d" % (N, idx)
        order = sorted(x)
        args = lambda sub: " ".join("(%s)" % sub[t] for t in order)
        xb = " ".join(x[t] for t in order)
        L = []
        L.append("/-- The steps of `k` rounds of inner loop %d. -/" % idx)
        L.append("def %s : Nat → %s → Nat" % (tname, " → ".join(["Nat"] * len(x))))
        L.append("  | 0, %s => 0" % ", ".join("_" for _ in x))
        L.append("  | k + 1, %s => %s + %s k %s" % (", ".join(x[t] for t in order), s_with(first), tname, args(ih_args)))
        L.append("")
        L.append("/-- `k` rounds of inner loop %d. -/" % idx)
        L.append("theorem %s (k %s : Nat)%s :" % (iname, xb, ctx_b))
        L.append("    steps (%s k %s) %s = some %s := by" % (tname, xb, cfg_with(start("k")), cfg_with(end("k"))))
        gen = (" generalizing " + " ".join(x[t] for t in inc)) if inc else ""
        L.append("  induction k%s with" % gen)
        L.append("  | zero => simp [%s]" % tname)
        L.append("  | succ k ih =>")
        L.append("    have h1 := %s %s%s" % (cname, args(first), ctx_a))
        L.append(("    have h2 := ih %s" % " ".join("(%s)" % ih_args[t] for t in inc)) if inc else "    have h2 := ih")
        rw = []
        for t in dec:
            rw.append((ex(t, first[t], c[t] + d[t]), ex(t, "%s + %d * k" % (x[t], -dl[t]))))
        for t in inc:
            rw.append((ex(t, x[t], c[t] + d[t]), ex(t, "%s + %d" % (x[t], dl[t]))))
        for a, b in rw:
            L.append("    try rw [show (%s : Nat) = %s from by omega] at h1" % (a, b))
        L.append("    have h := steps_seq trans h1 h2")
        for t in inc:
            a = ex(t, "%s + %d + %d * k" % (x[t], dl[t], dl[t]))
            b = ex(t, "%s + %d * (k + 1)" % (x[t], dl[t]))
            L.append("    try rw [show (%s : Nat) = %s from by omega] at h" % (a, b))
        L.append("    exact h")
        L.append("")
        L.append("attribute [irreducible] %s" % tname)
        return R["cyc"] + "\n" + "\n".join(L) + "\n"

    # the run ---------------------------------------------------------------------------------
    def run(self, cfg, stop, env, max_moves=20000):
        trace, seen, n = [], {}, 0
        while not stop(cfg):
            n += 1
            if n > max_moves:
                raise RuntimeError("no stop after %d moves: %s" % (max_moves, cfg))
            C = nf(cfg)
            k = shape(C)
            if k in seen:
                i0, A = seen[k]
                if self.try_loop(A, C, cfg, len(trace) - i0, env, trace):
                    seen = {}
                    continue
            seen[k] = (len(trace), C.copy())
            plain_moves(self.m, cfg, trace, self.name)
        return cfg, trace

    def try_loop(self, A, B, cfg, n_moves, env, trace):
        """A, B: the normal forms at the earlier and the present visit of one shape; cfg: the present
        configuration, changed in place if the loop is applied."""
        eA, eB = exps(A), exps(B)
        d = []
        for a, b in zip(eA, eB):
            df = b - a
            if not df.is_const():
                return False
            d.append(df.k)
        nt = len(d)
        dec = [t for t in range(nt) if d[t] < 0]
        if not dec:
            return False
        val = lambda e: e.subs(env)
        if min(val(eB[t]) // -d[t] for t in dec) < 3:
            return False                                  # nearly over: steps do it
        key = (shape(A), tuple(d))
        if key not in self.cache:
            self.log("recurrence after", n_moves, "moves, shifts", d, "at", B)
            try:
                mult = []
                for e in eB:
                    g = 0
                    for a in e.c.values():
                        g = _gcd(g, a)
                    mult.append(g)
                R = self.round_lemma(A, d, n_moves, [val(e) for e in eB], mult)
                R["text"] = self.iter_lemma(R)
                self.lemmas.append(None)       # the text is put in when the loop is first used
                self.cache[key] = R
            except IterFail as e:
                self.log("loop not used:", e)
                self.cache[key] = None
        R = self.cache[key]
        if R is None:
            return False
        names, c, p, idx = R["names"], R["c"], R["p"], R["idx"]
        t0 = min(dec, key=lambda t: (val(eB[t]) - c[t]) // -d[t])
        e0, D0 = eB[t0], -d[t0]
        if any(a % D0 for a in e0.c.values()):
            raise NeedSplit(Rep(B_word(B, t0), e0))      # ask for the block in multiples of D0
        q = (e0.k - c[t0]) // D0
        K = Lin(q, {v: a // D0 for v, a in e0.c.items()})
        if not K.surely_ge(1):
            if K.vars() and len(self.loops) < 1:
                raise NeedSplit(Rep(B_word(B, t0), e0))      # ask for a larger constant part
            return False
        xs = {}
        for t in range(nt):
            if names[t] is None:
                continue
            e = eB[t] - c[t] - (-d[t] * K if d[t] < 0 else 0)
            if e.k % p[t] or any(a % p[t] for a in e.c.values()):
                self.log("loop %d not used here: block %d is not %d*x + %d" % (idx, t, p[t], c[t]))
                return False
            xs[t] = Lin(e.k // p[t], {v: a // p[t] for v, a in e.c.items()})
            if not xs[t].surely_ge(0):
                neg = [(v, -a) for v, a in e.c.items() if a < 0]
                own = sorted(eB[t].vars() - set(v for v, _ in neg))
                if neg and own:
                    # the block must hold what K rounds take from it: couple it to the variable that counts the rounds
                    raise NeedCouple(own[0], neg[0][0], neg[0][1])
                if not neg and eB[t].vars():
                    raise NeedSplit(Rep(B_word(B, t), eB[t]))      # ask for a larger constant part
                self.log("loop %d not used here: block %d may run out first" % (idx, t))
                return False
        self.lemmas[idx - 1] = R["text"]
        to_nf(cfg, trace, self.name)
        before = cfg.copy()
        C = with_exps(B, [eB[t] + d[t] * K for t in range(nt)])
        cfg.left, cfg.right = C.left, C.right
        order = sorted(xs)
        N = self.name
        dl = {t: d[t] // p[t] for t in order}
        targs = " ".join("(%s)" % xs[t].lean() for t in order)
        lp = Loop()
        lp.count = "%s_time%d (%s) %s" % (N, idx, K.lean(), targs)
        ctxs = []
        for y in R["S"].contexts():
            if y not in ctxs:
                ctxs.append(y)

        def lines(i, a, b):
            out = ["  have h%d : steps (%s) %s = some %s := by" % (i, lp.count, symtm.cfg_term(a), symtm.cfg_term(b)),
                   "    have h := %s_iter%d (%s) %s%s" % (N, idx, K.lean(), targs, (" " + " ".join(ctxs)) if ctxs else "")]
            ea, eb, seen, pre = exps(a), exps(b), set(), []
            for t in order:
                X, Kt = "(%s)" % xs[t].lean(), "(%s)" % K.lean()
                st = exp_text(p[t], c[t], "%s + %d * %s" % (X, -dl[t], Kt) if dl[t] < 0 else X)
                en = exp_text(p[t], c[t], "%s + %d * %s" % (X, dl[t], Kt) if dl[t] > 0 else X)
                for l, r in ((st, ea[t].lean()), (en, eb[t].lean())):
                    if (l, r) not in seen and l != r:
                        seen.add((l, r))
                        pre.append("  have a%d_%d : (%s : Nat) = %s := by omega" % (i, len(pre), l, r))
                        out.append("    try rw [a%d_%d] at h" % (i, len(pre) - 1))
            out.append("    exact h")
            return out, pre
        lp.lines = lines
        s = R["s"]
        first = {names[t]: (xs[t] + (-dl[t]) * K if dl[t] < 0 else xs[t]) for t in order}
        s_first = lin(s.k)
        for v, a in s.c.items():
            s_first = s_first + a * first[v]
        delta = sum(a * dl[int(v[1:])] for v, a in s.c.items())
        self.loops.append({"K": K, "first": s_first, "delta": delta})
        trace.append(("ext", before, cfg.copy(), lp))
        self.log("loop", idx, "rounds", K, "=", K.subs(env))
        if os.environ.get("ITERSYM_CHECK"):
            sub = lambda c: with_exps(c, [lin(e.subs(env)) for e in exps(c)])
            a0, b0 = sub(before), sub(cfg)
            a0.steps = lin(0)
            T = K.subs(env) * s_first.subs(env) + delta * K.subs(env) * (K.subs(env) - 1) // 2
            try:
                fin = symtm.run(self.m, a0, lambda c: c.steps.k >= T, max_moves=10 ** 6)
                ok = fin.steps.k == T and symtm.same_config(nf(fin), nf(b0))
            except Exception as e:
                ok = repr(e)
            self.log("   check:", ok, "steps", T, "first", s_first, "delta", delta, "\n   ", before, "\n   ", cfg)
            if ok is not True:
                self.log("    got", nf(fin) if not isinstance(ok, str) else "", fin.steps)
        return True

    def loop_steps(self, env):
        tot = 0
        for lp in self.loops:
            K = lp["K"].subs(env)
            tot += K * lp["first"].subs(env) + lp["delta"] * K * (K - 1) // 2
        return tot


def exp_text(p, c, sub):
    """The Lean text of p * (sub) + c, written as Lin.lean writes it."""
    return Lin(c, {"ZZ": p}).lean().replace("ZZ", "(%s)" % sub)


def B_word(cfg, t):
    return [x for x in cfg.left + cfg.right if isinstance(x, Rep)][t].word


# ---------------------------------------------------------------- Lean
def prove(m, name, start, env, steps, max_moves=20000, log=None):
    """Run `start` for the observed number of steps (under `env`) with inner loops iterated.  Returns
    (lean text, final config, runner) or raises."""
    R = Runner(m, name, log)
    done = lambda c: c.steps.subs(env) + R.loop_steps(env) >= steps
    fin, trace = R.run(start.copy(), done, env, max_moves)
    if fin.steps.subs(env) + R.loop_steps(env) != steps:
        raise IterFail("a shift rule or a loop jumps over the visit")
    if not R.loops:
        raise IterFail("no inner loop found")
    extra = [t[3].count for t in trace if t[0] == "ext" and isinstance(t[3], Loop)]
    th = symtm.prove_trace(name, start, fin, trace, extra_count=extra)
    return rep_pow_lemma(name) + "\n" + "\n".join(x for x in R.lemmas if x) + "\n" + th, fin, R
