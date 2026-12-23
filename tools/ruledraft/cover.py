#!/usr/bin/env python3
"""Finish the coverage of a machine's visits by Lean rules: every visit of the first STEPS steps, not only the
common kinds.

    python3 cover.py MACHINE [--steps 1e9] [--budget 1400] [--json OUT] [--write] [--check]

`autoprove.py` proves the visit-to-visit rules that occur at least three times among the last 20,000 visits and
whose exponents after the visit are exponents before plus a constant.  What it leaves out are mostly the phase
changes: a block is used up and the tape is rebuilt, so the new exponents are products and sums of the old ones,
and each kind is seen once or twice in a run.  This program keeps autoprove's rules (same order, same names) and
then goes through every pair of consecutive visits to the same end that no rule covers yet:

1. autoprove's window rule, for a single occurrence;
2. an *open* rule: the start is the tape at the first visit, with the big exponents as variables, and the end is
   whatever the symbolic run (`bbtools.symtm`) reaches after the observed number of steps, so exponents after may
   be any linear expressions of those before.  The way a block is written is searched block by block (`OPTS`):
   `(w)^(md·v + c)`, `(w^md)^(v + q)` with the remainder before or behind, literal copies on one side or both;
   small blocks first as variables, then at their observed size;
3. a pair with visits to the other end in between that no single rule covers is a *chain*: the leg to the other
   end, the other end's visit rules, the leg back.  The two legs are proved as rules of their own (`leg_…`), and
   the pair counts as covered by a chain when every link is an instance of a proved rule.

A rule applies to an observed pair when its start pattern fits the tape and, for open rules, its step count at
those exponents is the observed one (so its end is the next visit).  Lean is the judge of the rules
(`--write --check` puts them in `holdouts/<machine>/lean/VisitRules.lean` and compiles it); which rule applies
where in the run is computed here and is trusted computation.  Nothing here says that later visits are covered:
a pair that stays uncovered, or a new kind of visit after STEPS, is where a rule table is still open.
"""
import argparse
import collections
import json
import os
import signal
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(REPO, "tools", "py"))

import autoprove  # noqa: E402
import itersym  # noqa: E402
import ruledraft  # noqa: E402
from bbtools import symtm  # noqa: E402
from bbtools.machine import Machine  # noqa: E402

MAX_MOVES = int(os.environ.get("COVER_MAX_MOVES", 20000))   # symbolic moves (steps and shift rules) in one rule
MAX_PROOF = int(os.environ.get("COVER_MAX_PROOF", 150000))  # characters of one theorem: longer ones (a long run from one fixed tape) cost Lean gigabytes
MAX_PROOF_ITER = int(os.environ.get("COVER_MAX_PROOF_ITER", 400000))  # the same for a rule with its loop lemmas
ATTEMPT_SECONDS = int(os.environ.get("COVER_ATTEMPT_SECONDS", 120))   # one proof search (all its tries)


class _TimeUp(BaseException):
    pass


MAX_LITERAL = 200   # a rule with no variable may not hold a longer literal block (164 copies: 13 s of Lean; 1,688: never)
MAX_FILE = int(os.environ.get("COVER_MAX_FILE", 1000000))  # characters of one VisitRules.lean (see trim)
# How a variable block of word w with observed exponent k is written, tried in this order when the run gets stuck
# on that block: (md, mode, cap) with c = k mod md + md·min(k div md, cap) cells kept explicit.
#   plain   (w)^(md·v + c)                 gback/gfront   (w^md)^(v + c div md) with c mod md copies behind/before
#   back/front   (w^md)^v with c copies behind/before        both   c copies split between the two sides
OPTS = [(1, "plain", 2), (3, "gback", 2), (3, "gfront", 2), (2, "gback", 2), (2, "gfront", 2), (3, "gback", 5),
        (3, "gfront", 5), (3, "gback", 16), (3, "gfront", 16), (3, "gback", 40), (1, "plain", 40), (6, "gback", 2),
        (6, "gfront", 2), (4, "gback", 2), (4, "gfront", 2), (3, "back", 2), (3, "front", 2), (3, "both", 4),
        (1, "both", 8), (2, "both", 4), (6, "both", 4), (4, "both", 4), (2, "back", 2), (2, "front", 2),
        (4, "back", 2), (4, "front", 2), (6, "back", 2), (6, "front", 2), (1, "plain", 6), (3, "back", 5),
        (3, "front", 5), (2, "back", 5), (6, "back", 4), (12, "back", 2)]
# for rules with inner loops: the block as (w)^(md·v + c), never as literal copies (the run regroups a block itself
# where a shift rule needs several copies at a time, and literal copies make the proofs many times longer)
OPTS_ITER = [(md, "plain", cap) for cap in (2, 8, 40) for md in (1, 3, 2, 6, 4, 12)]
VARMINS = (2, 12, 100, 3000)   # blocks shorter than this stay at their observed size.  Larger blocks are always
# variables: Lean does not get through a run from a tape with a literal block of thousands of cells


class _Count(list):
    """A trace that only counts the moves."""
    n = 0

    def append(self, x):
        self.n += 1


def retokenize(tk, vocab):
    """Long literal stretches of a token list as repeats of a word of up to 6 cells (at least 6 copies); new words
    are appended to `vocab`."""
    out = []
    for s, k in tk:
        if not isinstance(s, str) or len(s) * k < 24:
            out.append((s, k))
            continue
        x, i, lit = s * k, 0, ""
        while i < len(x):
            best = None
            for p in range(1, 7):
                w = x[i:i + p]
                if len(w) < p:
                    break
                n = 1
                while x.startswith(w, i + n * p):
                    n += 1
                if n >= 6 and (best is None or n * p > best[0] * best[1]):
                    best = (n, p)
            if best:
                n, p = best
                if lit:
                    out.append((lit, 1))
                    lit = ""
                w = x[i:i + p]
                if w not in vocab:
                    vocab.append(w)
                out.append((vocab.index(w), n))
                i += n * p
            else:
                lit += x[i]
                i += 1
        if lit:
            out.append((lit, 1))
    return out


def render(spec, vocab, side, state, whole):
    """symtm configuration for `spec`: the tokens from the visited end, each (sym, exponent) with an integer
    exponent or (var, c, md, mode) as in OPTS.  None if the end cell cannot be written as a literal."""
    its = []   # ("c", cells) | ("r", word, coef, var, const): word^(coef·var + const)

    def cells(x):
        if not x:
            return
        if its and its[-1][0] == "c":
            its[-1] = ("c", its[-1][1] + x)
        else:
            its.append(("c", x))

    for sym, e in (spec if side == "L" else spec[::-1]):
        if isinstance(sym, str):
            cells(sym * e)
            continue
        w = vocab[sym]
        if isinstance(e, int):
            if e >= 6:
                its.append(("r", w, 0, None, e))
            else:
                cells(w * e)
            continue
        v, c, md, mode = e[:4]
        cp = e[4] if len(e) > 4 and e[4] else {}
        if cp:      # coupled to other variables: + a·u copies, written in units of the repeated word
            g = 1 if mode == "plain" else md
            its.append(("r", w if mode == "plain" else w * md, md if mode == "plain" else 1, v,
                        c if mode == "plain" else c // md, "".join("+%d*%s" % (a // g, u) for u, a in sorted(cp.items()))))
            if mode != "plain":
                cells(w * (c % md))
            continue
        if mode == "plain":
            its.append(("r", w, md, v, c))
        elif mode == "back":
            its.append(("r", w * md, 1, v, 0))
            cells(w * c)
        elif mode == "front":
            cells(w * c)
            its.append(("r", w * md, 1, v, 0))
        elif mode == "gback":
            its.append(("r", w * md, 1, v, c // md))
            cells(w * (c % md))
        elif mode == "gfront":
            cells(w * (c % md))
            its.append(("r", w * md, 1, v, c // md))
        else:
            f = md * ((c // md) // 2)
            cells(w * f)
            its.append(("r", w * md, 1, v, 0))
            cells(w * (c - f))
    if side == "R" and its and its[-1][0] == "r":   # the head stands on the last cell: take one copy out
        _, w, coef, v, const = its[-1][:5]
        if const < 1:
            return None
        its[-1] = ("r", w, coef, v, const - 1) + its[-1][5:]
        cells(w)

    def count(i):
        _, _, coef, v, const = i[:5]
        if v is None:
            return str(const)
        return (("%d*%s" % (coef, v)) if coef > 1 else v) + (i[5] if len(i) > 5 else "") + ("+%d" % const if const else "")

    def text(xs):
        return " ".join(" ".join(i[1]) if i[0] == "c" else "(%s)^%s" % (i[1], count(i))
                        for i in xs if not (i[0] == "r" and i[3] is None and i[4] == 0))

    far = "0^inf" if whole else ("R" if side == "L" else "L")
    if side == "L":
        return "0^inf %s> %s %s" % (state, text(its), far)
    if not its or its[-1][0] != "c":
        return None
    body = its[:-1] + ([("c", its[-1][1][:-1])] if len(its[-1][1]) > 1 else [])
    return "%s %s %s> %s 0^inf" % (far, text(body), state, its[-1][1][-1])


class Cover:
    def __init__(self, m, budget=1400, log=None, iterate=True, iter_chains=False):
        self.iterate, self.iter_chains = iterate, iter_chains
        self.window_attempt = self.timed(self.window_attempt)
        self.open_attempt = self.timed(self.open_attempt)
        self.iter_attempt = self.timed(self.iter_attempt)
        self.m, self.mm = m, Machine.parse(m)
        self.budget, self.t0 = budget, time.time()
        self.log = log or (lambda *a: None)
        self.proved, self.rules = [], []      # JSON entries, and the matching data of the same rules
        self.evs = self.toks = self.vocab = self.pairs = None
        self.covered, self.fails = set(), {}

    def timed(self, fn):
        """An attempt with a time limit: on tapes of tens of thousands of cells one search can take hours."""
        def f(pair):
            def stop(*_):
                raise _TimeUp()
            old = signal.signal(signal.SIGALRM, stop)
            signal.setitimer(signal.ITIMER_REAL, ATTEMPT_SECONDS)
            try:
                return fn(pair)
            except _TimeUp:
                return None, None, ["time limit of %d s for one attempt" % ATTEMPT_SECONDS]
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
                signal.signal(signal.SIGALRM, old)
        return f

    def late(self):
        return time.time() - self.t0 > self.budget

    # ------------------------------------------------------------------ proving one rule
    def window_attempt(self, pair):
        """autoprove's rule for one observed pair (exponents after = before + constant)."""
        errs = []
        for md in (1, 2, 3, 4, 6):
            for sp, cap in ((False, 2), ("back", 2), ("front", 2), ("both", 4)):
                th, rule = autoprove.window_rule(self.m, pair, self.toks, self.evs, self.vocab, md, cap=cap, split=sp)
                if th:
                    return th, rule, errs
                errs.append("md %d %s: %s" % (md, sp or "", rule))
        return None, None, errs

    def open_rule(self, pair, varmin, iterate=False):
        """The rule from the tape at event a to whatever the run reaches after the observed number of steps."""
        evs, vocab = self.evs, self.vocab
        a, b = pair
        side, steps = evs[a]["side"], evs[b]["step"] - evs[a]["step"]
        X = self.toks[a] if side == "L" else self.toks[a][::-1]
        nx, P, opt, err, tried, couple = len(X), 1, {}, "", [], {}
        OPTS = OPTS_ITER if iterate else globals()["OPTS"]
        for _ in range(120 if iterate else 80):
            whole = P >= nx
            if (not whole and P > 60) or (whole and nx > 40):
                return None, "window too long (%d tokens)" % P
            spec, bspec, env = [None] * P, [None] * P, {}
            bad = None
            for coupled in (False, True):       # a coupled block needs the values of the others
                for t in range(P):
                    s, k = X[t]
                    if isinstance(s, str) or k < varmin:
                        spec[t] = bspec[t] = (s, k)
                        continue
                    cp = couple.get(t)
                    if bool(cp) != coupled:
                        continue
                    md, mode, cap = OPTS[opt.get(t, 0)]
                    if cp:
                        if any(u not in env for u in cp) or mode in ("back", "front", "both"):
                            bad = "coupling of block %d does not fit its grouping" % t
                            continue
                        cp = {u: -(-a // md) * md for u, a in cp.items()}     # in whole groups, rounded up
                        k -= sum(a * env[u] for u, a in cp.items())
                        if k < 0:
                            bad = "coupling of block %d does not fit the observed tape" % t
                            continue
                    c = k % md + md * min(k // md, cap)
                    spec[t] = (s, ("v%d" % t, c, md, mode, cp))
                    bspec[t] = (s, ("v%d" % t, c, md, X[t][1], cp))
                    env["v%d" % t] = (k - c) // md
            if bad:
                return None, bad
            start = render(spec, vocab, side, evs[a]["state"], whole)
            if not start:
                if 0 in opt or "v0" in env:
                    if opt.get(0, 0) + 1 < len(OPTS):
                        opt[0] = opt.get(0, 0) + 1
                        continue
                return None, "end cell inside a repeat"
            try:
                c0 = symtm.Config.parse(start)
                if iterate:
                    th, fin, R = itersym.prove(self.mm, "rule", c0, env, steps, MAX_MOVES)
                    if len(th) > MAX_PROOF_ITER:
                        return None, "proof too long (%d characters)" % len(th)
                    return th, {"side": side, "q0": evs[a]["state"], "q1": evs[b]["state"], "P": P, "whole": whole,
                                "bspec": bspec, "start": start, "end": repr(fin),
                                "steps": (fin.steps.k, dict(fin.steps.c)), "open": True,
                                "loops": [(lp["K"].k, dict(lp["K"].c), lp["first"].k, dict(lp["first"].c), lp["delta"])
                                          for lp in R.loops]}
                fin = symtm.run(self.mm, c0.copy(), lambda c: c.steps.subs(env) >= steps, max_moves=MAX_MOVES,
                                rotate=True, trace=_Count())
                if fin.steps.subs(env) != steps:
                    return None, "a shift rule jumps over the visit"
                if any(x < 0 for x in fin.steps.c.values()):
                    return None, "negative step coefficient"
                th, _ = symtm.prove(self.mm, "rule", c0, fin, rotate=True, max_moves=MAX_MOVES + 10, count_first=True)
                if len(th) > MAX_PROOF:
                    return None, "proof too long (%d characters)" % len(th)
                return th, {"side": side, "q0": evs[a]["state"], "q1": evs[b]["state"], "P": P, "whole": whole,
                            "bspec": bspec, "start": start, "end": repr(fin),
                            "steps": (fin.steps.k, dict(fin.steps.c)), "open": True}
            except Exception as e:   # the symbolic run or the proof writer gave up: widen, regroup or report
                err = type(e).__name__ + ": " + str(e)[:150]
                if isinstance(e, itersym.NeedGroup):      # a block is crossed p copies at a time: group it so
                    vs = [int(x) for x in re.findall(r"v(\d+)", str(e.args[0].n))]
                    need = lambda t: OPTS[opt.get(t, 0)][0] * e.args[1] // itersym._gcd(OPTS[opt.get(t, 0)][0], e.args[1])
                    nxt = [(t, i) for t in vs if t < P for i in range(len(OPTS))
                           if i != opt.get(t, 0) and OPTS[i][0] % need(t) == 0 and OPTS[i][2] >= OPTS[opt.get(t, 0)][2]]
                    if nxt:
                        opt[nxt[0][0]] = nxt[0][1]
                        continue
                    return None, err
                if isinstance(e, itersym.NeedCouple):
                    u, vb, a_ = e.args
                    t = int(u[1:])
                    if t < P and sum(couple.get(t, {}).values()) < 200:
                        couple.setdefault(t, {})
                        couple[t][vb] = couple[t].get(vb, 0) + a_
                        continue
                    return None, err
                if "TouchContext" in err and not whole:
                    P += 1
                    continue
                if "NeedSplit" in err:
                    vs = [int(x) for x in re.findall(r"v(\d+)", err)]
                    vs = [t for t in vs if t < P and opt.get(t, 0) + 1 < len(OPTS)]
                    if vs:
                        opt[vs[0]] = opt.get(vs[0], 0) + 1
                        tried.append("v%d as %s" % (vs[0], OPTS[opt[vs[0]]][:2]))
                        continue
                return None, err
        return None, "tries exhausted: " + err

    def recount(self, rule, th):
        try:
            return symtm.prove(self.mm, "rule", rule["start"], rule["end"], rotate=True, max_moves=MAX_MOVES,
                               count_first=True)[0]
        except Exception:
            return th

    def open_attempt(self, pair):
        errs = []
        for varmin in VARMINS:
            th, rule = self.open_rule(pair, varmin)
            if th:
                rule["concrete"] = not any(isinstance(k, tuple) for _, k in rule["bspec"])   # one observed tape
                big = max([k for _, k in rule["bspec"] if isinstance(k, int)] or [0])
                if rule["concrete"] and big > MAX_LITERAL:
                    errs.append("observed tape with a block of %d copies: too heavy for Lean" % big)
                    continue
                return th, rule, errs
            errs.append("open, blocks under %d fixed: %s" % (varmin, rule))
        return None, None, errs

    def iter_attempt(self, pair):
        """An open rule whose run iterates inner loops (`itersym`): the round lemma, its induction and the rule."""
        errs = []
        for varmin in (12, 2, 100):
            if self.late():
                break
            th, rule = self.open_rule(pair, varmin, iterate=True)
            if th:
                rule["concrete"] = False
                return th, rule, errs
            errs.append("iterated, blocks under %d fixed: %s" % (varmin, rule))
        return None, None, errs

    # ------------------------------------------------------------------ matching
    def words(self, rule):
        if "words" not in rule:
            rule["words"] = [x if isinstance(x, str) else self.vocab[x] for x, _ in rule["bspec"]]
        return rule["words"]

    def matches(self, rule, p):
        """Is the observed link p = (a, b) an instance of the rule?  Start pattern, states and, for an open rule,
        the step count."""
        evs, vocab = self.evs, self.vocab
        a, b = p
        if evs[a]["side"] != rule["side"] or evs[a]["state"] != rule["q0"] or evs[b]["state"] != rule["q1"]:
            return False
        X = self.toks[a] if rule["side"] == "L" else self.toks[a][::-1]
        P, words = rule["P"], self.words(rule)
        if len(X) < P or (rule["whole"] and len(X) != P):
            return False
        env = {}
        for coupled in (False, True):
            for t in range(P):
                s, k = X[t]
                rs, e = rule["bspec"][t]
                if isinstance(e, int):
                    if not coupled and (isinstance(s, str) != isinstance(rs, str) or k != e
                                        or (s if isinstance(s, str) else vocab[s]) != words[t]):
                        return False
                    continue
                cp = e[4] if len(e) > 4 and e[4] else None
                if bool(cp) != coupled:
                    continue
                if isinstance(s, str) != isinstance(rs, str) or (s if isinstance(s, str) else vocab[s]) != words[t]:
                    return False
                if cp:
                    k -= sum(a_ * env[u] for u, a_ in cp.items())
                if k < e[1] or (k - e[1]) % e[2]:
                    return False
                env[e[0]] = (k - e[1]) // e[2]
        if not rule.get("open"):
            return True
        k0, cs = rule["steps"]
        tot = k0 + sum(cs[v] * env[v] for v in cs)
        if rule.get("loops"):
            ev = lambda k, c: k + sum(a_ * env[v] for v, a_ in c.items())
            for k0, kc, f0, fc, delta in rule["loops"]:
                K = ev(k0, kc)
                if K < 0:
                    return False
                tot += K * ev(f0, fc) + delta * K * (K - 1) // 2
        return tot == evs[b]["step"] - evs[a]["step"]

    def add(self, th, rule, hit, how, leg=False):
        name = "%s_%s_%d" % ("leg" if leg else "visit", rule["side"], len(self.proved) + 1)
        if "/-- Visit rule" not in th and "/-- Leg to" not in th:
            if leg:
                doc = "Leg to the other end: `%s` to `%s`." % (rule["start"], rule["end"])
            else:
                doc = "Visit rule: `%s` to `%s` (applies to %d of the %d observed consecutive same-end visits)." % (
                    rule["start"], rule["end"], len(hit), len(self.pairs))
            if rule.get("loops"):
                doc += " The run goes through %d inner loop%s, each a number of rounds that grows with the tape." % (
                    len(rule["loops"]), "" if len(rule["loops"]) == 1 else "s")
            th = th.replace("theorem rule ", "/-- %s -/\ntheorem rule " % doc, 1)
        th = th.replace("theorem rule ", "theorem %s " % name, 1).replace("rule_", name + "_")
        rule["leg"] = leg
        self.words(rule)
        self.rules.append(rule)
        self.proved.append({"name": name, "count": len(hit), "start": rule["start"], "end": rule["end"], "how": how,
                            "lean": th})
        if not leg:
            self.covered.update(hit)

    # ------------------------------------------------------------------ one window of the run
    def window(self, steps, nev, batch_pass):
        r = ruledraft.draft(self.m, steps, nev, keep=True)
        if "_int" not in r:
            return {"steps": steps, "note": r.get("verdict")}
        it = r["_int"]
        self.evs, self.toks, self.vocab, seq = it["evs"], it["toks"], list(it["vocab"]), it["seq"]
        del it, r
        evs = self.evs
        self.pairs = pairs = [(pi, idx) for _, pi, idx in seq]
        kind_of = {(pi, idx): k for k, pi, idx in seq}
        kinds = collections.Counter(k for k, _, _ in seq)
        self.covered, self.fails = covered, fails = set(), {}
        out = {"steps": steps, "pairs": len(pairs), "first_step": evs[0]["step"], "last_step": evs[-1]["step"]}

        if batch_pass:   # exactly autoprove.autoprove's loop, so its rules keep their order and names
            by_kind = collections.defaultdict(list)
            for k, pi, idx in seq:
                by_kind[k].append((pi, idx))
            for k, c in kinds.most_common():
                if len(self.proved) >= 16 or c < 3:
                    break
                todo, tries = [p for p in by_kind[k] if p not in covered], 0
                while len(todo) >= 3 and tries < 3 and len(self.proved) < 16:
                    tries += 1
                    pair = todo[len(todo) // 2]
                    th, rule, _ = self.window_attempt(pair)
                    if not th:
                        break
                    hit = [p for p in pairs if p not in covered and autoprove.matches(rule, p, self.toks, evs)]
                    if pair not in hit or len(hit) < 3:
                        break
                    self.add(th, rule, hit, "batch")
                    todo = [p for p in todo if p not in covered]
            out["batch_rules"], out["batch_covered"] = len(self.proved), len(covered)

        self.toks0 = self.toks
        self.toks = [retokenize(t, self.vocab) for t in self.toks]
        for rule in self.rules:
            if not rule["leg"]:
                covered.update(p for p in pairs if p not in covered and self.matches(rule, p))

        # every remaining pair, commonest kind first
        prove, symtm.prove = symtm.prove, self._short_prove(symtm.prove)
        try:
            for pair in sorted([p for p in pairs if p not in covered], key=lambda p: (-kinds[kind_of[p]], p)):
                if pair in covered:
                    continue
                if self.late():
                    fails[pair] = ["time budget"]
                    continue
                if pair[1] - pair[0] > 6:
                    fails[pair] = ["chain of %d visits to the other end" % (pair[1] - pair[0] - 1)]
                    continue
                th, rule, errs = self.window_attempt(pair)
                how = "window"
                if th:   # the same rule with the step count proved first: Lean checks long chains much faster
                    th = self.recount(rule, th)
                if not th:
                    th, rule, e2 = self.open_attempt(pair)
                    errs = e2
                    how = "observed tape" if th and rule["concrete"] else "open"
                if not th and self.iterate:
                    th, rule, e3 = self.iter_attempt(pair)
                    errs = errs + e3
                    how = "iterated"
                if not th:
                    fails[pair] = errs
                    self.log("fail", pair)
                    continue
                hit = [p for p in pairs if p not in covered and self.matches(rule, p)]
                if pair not in hit:
                    fails[pair] = errs + ["the proved rule does not match its own example"]
                    continue
                self.add(th, rule, hit, how)
                self.log("rule", pair, len(hit), how)
        finally:
            symtm.prove = prove

        # chains: leg to the other end, the other end's visit rules, leg back
        legs = {}

        def leg(i):
            if i not in legs:
                p = (i, i + 1)
                legs[i] = any(rule["leg"] and self.matches(rule, p) for rule in self.rules)
                if not legs[i] and not self.late():
                    th, rule, errs = self.open_attempt(p)
                    if not th and self.iterate:
                        th, rule, e3 = self.iter_attempt(p)
                        errs = errs + e3
                    if th and self.matches(rule, p):
                        self.add(th, rule, [p], "leg", leg=True)
                        legs[i] = True
                    else:
                        fails[p] = errs
            return legs[i]

        chains = {}
        for p in pairs:
            a, b = p
            if p in covered or b - a < 2:
                continue
            inner = all((i, i + 1) in covered for i in range(a + 1, b - 1))
            if self.iter_chains and inner and not self.late():   # the whole chain as one rule: the visits to the
                th, rule, errs = self.iter_attempt(p)             # other end are rounds of a loop
                if th and self.matches(rule, p):
                    self.add(th, rule, [q for q in pairs if q not in covered and self.matches(rule, q)], "iterated")
                    self.log("chain as one rule", p)
                    continue
            c = {"links": b - a, "inner": inner, "leg_out": leg(a) if inner else None,
                 "leg_back": leg(b - 1) if inner else None}
            c["ok"] = bool(inner and c["leg_out"] and c["leg_back"])
            if not c["ok"] and b - a <= 40 and not self.late():   # short chain with a link missing: one rule after all?
                th, rule, errs = self.open_attempt(p)
                if th and self.matches(rule, p):
                    self.add(th, rule, [q for q in pairs if q not in covered and self.matches(rule, q)], "open")
                    continue
                fails[p] = errs
            if not c["ok"] and self.iterate and not self.iter_chains and not self.late():
                th, rule, errs = self.iter_attempt(p)
                if th and self.matches(rule, p):
                    self.add(th, rule, [q for q in pairs if q not in covered and self.matches(rule, q)], "iterated")
                    continue
                fails[p] = fails.get(p, []) + errs
            chains[p] = c
            self.log("chain", p, c)

        def show(i, width=300):
            x = " ".join((s if isinstance(s, str) else self.vocab[s]) if k == 1 and isinstance(s, str)
                         else "(%s)^%d" % (s if isinstance(s, str) else self.vocab[s], k) for s, k in self.toks[i])
            return x if len(x) <= width else x[:width // 2] + " ... " + x[-width // 2:]

        open_pairs = []
        for p in pairs:
            if p in covered or (p in chains and chains[p]["ok"]):
                continue
            a, b = p
            why = fails.get(p, [])
            if p in chains and chains[p]["inner"]:
                why = why + ["leg out: " + "; ".join(fails.get((a, a + 1), ["ok"])[-1:]),
                             "leg back: " + "; ".join(fails.get((b - 1, b), ["ok"])[-1:])]
            open_pairs.append({"pair": p, "side": evs[a]["side"], "q0": evs[a]["state"], "q1": evs[b]["state"],
                               "step0": evs[a]["step"], "step1": evs[b]["step"], "chain": chains.get(p),
                               "before": show(a), "after": show(b), "why": [y[:200] for y in why[-3:]]})
        hits, seen, use = {}, set(), {}   # which rule covers which pair: the first that applies, in the order proved
        for rule, entry in zip(self.rules, self.proved):
            if rule["leg"]:
                mine = [[i, i + 1] for i, ok in sorted(legs.items()) if ok and self.matches(rule, (i, i + 1))]
                hits[entry["name"]] = len(mine)
                use[entry["name"]] = mine
                continue
            mine = [p for p in pairs if p in covered and p not in seen and (
                autoprove.matches(rule, p, self.toks0, evs) if entry["how"] == "batch" and batch_pass
                else self.matches(rule, p))]
            seen.update(mine)
            hits[entry["name"]] = len(mine)
            if len(mine) <= 20:
                use[entry["name"]] = [list(p) for p in mine]
        out["hits"] = hits
        out["use"] = use          # the pairs of each rule used at most 20 times (trim needs them)
        out["chain_list"] = [list(p) for p, c in chains.items() if c["ok"]]
        out.update(covered=len(covered), chains=sum(1 for c in chains.values() if c["ok"]),
                   chain_links=sum(c["links"] for c in chains.values() if c["ok"]), uncovered=len(open_pairs),
                   open=open_pairs)
        return out

    @staticmethod
    def _short_prove(prove):
        """autoprove.window_rule lets a proof search run 200,000 moves and keeps every configuration; for the
        one-off pairs that is gigabytes, and a rule that long would not compile anyway."""
        def f(*a, **k):
            if k.get("max_moves") == 200000:
                k["max_moves"] = 4000
            return prove(*a, **k)
        return f


def cover(m, steps=1e9, budget=1400, log=None, iterate=True, iter_chains=False):
    """Batch window first (the last 20,000 visits, autoprove's own pass), then every visit of the run."""
    c = Cover(m, budget, log, iterate, iter_chains)
    w1 = c.window(steps, 20000, True)
    w2 = c.window(steps, 10 ** 7, False) if "pairs" in w1 else w1
    return {"machine": m, "steps": steps, "batch": {k: v for k, v in w1.items() if k != "open"}, "run": w2,
            "rules": len(c.proved), "legs": sum(1 for p in c.proved if p["how"] == "leg"), "proved": c.proved,
            "seconds": round(time.time() - c.t0, 1)}


def trim(res, max_chars=None):
    """Keep the rule file under MAX_FILE characters: leave out the rules that cover the fewest visits per character
    of proof, and count their visits (and the chains that pass through them) as uncovered.  A file of fifteen
    megabytes of one-off rules takes Lean more memory than the machine has and says little about the machine."""
    if max_chars is None:      # a result can carry its own limit ("max_file", set by --max-file)
        max_chars = res.get("max_file") or MAX_FILE
    size = {p["name"]: len(p["lean"]) for p in res["proved"]}
    total = sum(size.values())
    wins = [w for w in (res["batch"], res["run"]) if "use" in w]
    if total <= max_chars or "left_out" in res or len(wins) < 2:
        return res
    how = {p["name"]: p["how"] for p in res["proved"]}
    cand = [n for n in size if how[n] != "leg" and all(n in w["use"] or not w["hits"].get(n) for w in wins)]
    # iterated rules last: they are long, used once or twice, and the ones that say most
    cand.sort(key=lambda n: (how[n] == "iterated", sum(w["hits"].get(n, 0) for w in wins) / size[n], -size[n]))
    def apply(drop):
        """The two windows without the rules in `drop`, and the legs that no remaining chain uses."""
        ws = []
        for w in wins:
            w = dict(w)
            gone = {tuple(p) for n in drop for p in w["use"].get(n, [])}
            broken = [c for c in w["chain_list"] if any(c[0] < x and y < c[1] for x, y in gone)]
            w["chain_list"] = [c for c in w["chain_list"] if c not in broken]
            w["covered"] -= len(gone)
            w["chains"] -= len(broken)
            w["chain_links"] -= sum(b - a for a, b in broken)
            w["uncovered"] += len(gone) + len(broken)
            w["left_out"] = {"pairs": len(gone), "chains": len(broken)}
            w["hits"] = {n: k for n, k in w["hits"].items() if n not in drop}
            ws.append(w)
        ends = [{(a, a + 1) for c in w["chain_list"] for a in (c[0], c[1] - 1)} for w in ws]
        idle = {n for n in size if how[n] == "leg" and not any(
            tuple(p) in e for w, e in zip(ws, ends) for p in w["use"].get(n, []))}
        return ws, idle

    for k in range(len(cand) + 1):   # the fewest rules left out that bring the file under the limit
        drop = set(cand[:k])
        ws, idle = apply(drop)
        if total - sum(size[n] for n in drop | idle) <= max_chars:
            break
    drop |= idle
    res = dict(res)
    res["batch"], res["run"] = ws
    res["proved"] = [p for p in res["proved"] if p["name"] not in drop]
    res["left_out"] = {"rules": len(drop), "characters": sum(size[n] for n in drop), "limit": max_chars}
    res["rules"] = len(res["proved"])
    res["legs"] = sum(1 for p in res["proved"] if p["how"] == "leg")
    return res


def write_and_check(res, check=True):
    m, run = res["machine"], res["run"]
    ns = autoprove.machine_ns(m)
    if not ns or not res["proved"]:
        return None
    d = os.path.join(REPO, "holdouts", m, "lean")
    doc = ("Visit-to-visit rules of %s, generated by `tools/ruledraft/autoprove.py` (batch decode pass) and "
           "`tools/ruledraft/cover.py` (coverage pass): a `visit_` rule takes the tape at one visit of the head to an "
           "end cell to the tape at the next visit to that end, a `leg_` rule to the next visit to the other end, for "
           "every value of the variables. Of the %d pairs of consecutive visits to the same end in the first %s steps "
           "from blank tape, %d are instances of one `visit_` rule, %d more are chains of these rules (a leg, visits "
           "to the other end, a leg back) and %d are not covered.%s Do not edit by hand."
           % (m, run["pairs"], ("%.0e" % res["steps"]).replace("e+0", "e").replace("e+", "e"), run["covered"],
              run["chains"], run["uncovered"],
              " %d more rules were found but left out to keep this file under %d characters; their visits count as "
              "not covered." % (res["left_out"]["rules"], res["left_out"]["limit"]) if "left_out" in res else ""))
    txt = symtm.rules_file("Machine", ns, [p["lean"] for p in res["proved"]], doc)
    txt = txt.replace("\nnamespace ", "\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 100000\n\nnamespace ", 1)
    with open(os.path.join(d, "VisitRules.lean"), "w") as f:
        f.write(txt)
    if not check:
        return None
    p = subprocess.run([os.path.join(REPO, "tools", "lean", "check.sh"), d, "Machine.lean", "VisitRules.lean"],
                       capture_output=True, text=True)
    return p.returncode == 0, (p.stdout + p.stderr)[-3000:]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("machine")
    ap.add_argument("--steps", type=float, default=1e9)
    ap.add_argument("--budget", type=float, default=1400, help="seconds for the proof search")
    ap.add_argument("--json", help="write the result (rules, counts, the open pairs and why) to this file")
    ap.add_argument("--from-json", help="skip the search: take the result of an earlier run")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--no-iterate", action="store_true", help="no inner loops (the first version of the pass)")
    ap.add_argument("--max-file", type=int, help="size limit of this machine's rule file in characters "
                    "(default %d); kept in the result" % MAX_FILE)
    ap.add_argument("--chains-as-rules", action="store_true",
                    help="try every chain as one rule with the other end's visits iterated")
    ap.add_argument("-v", action="store_true")
    a = ap.parse_args()
    if a.from_json:
        res = json.load(open(a.from_json))
    else:
        t0 = time.time()
        log = (lambda *x: print(round(time.time() - t0), *x, file=sys.stderr, flush=True)) if a.v else None
        res = cover(a.machine, a.steps, a.budget, log, not a.no_iterate, a.chains_as_rules)
        if a.max_file:
            res["max_file"] = a.max_file
        if a.json:
            with open(a.json, "w") as f:
                json.dump(res, f, indent=0)
    res = trim(res)
    summary = {k: res[k] for k in ("machine", "rules", "legs", "seconds", "left_out") if k in res}
    drop = ("open", "use", "chain_list")
    summary.update(batch={k: v for k, v in res["batch"].items() if k not in drop},
                   run={k: v for k, v in res["run"].items() if k not in drop})
    if a.write or a.check:
        r = write_and_check(res, a.check)
        if r is not None:
            summary["lean_ok"] = r[0]
            if not r[0]:
                summary["lean_log"] = r[1]
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
