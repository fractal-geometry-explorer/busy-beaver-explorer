#!/usr/bin/env python3
"""Draft rule table of a two-symbol machine, read off its run (a heuristic, not a proof).

    python3 ruledraft.py MACHINE [--steps 1e9] [--events 600] [--json out.json] [--md out.md]

1. `evsnap` runs the machine from blank tape and prints the whole tape at the last EVENTS moments at which the head
   stands on an end cell of the visited tape (events, per side; see evsnap.c).
2. A vocabulary of periodic words is chosen from those tapes: maximal stretches with period p <= 12 that repeat at
   least three times, the longest first, one spelling (rotation) per word, the one that covers most cells.
3. Each tape is read as tokens: w^k for a stretch of a vocabulary word, and literal cells between them.
4. Consecutive events on the same side are compared token by token.  The common prefix and suffix of the two word
   sequences (exponents ignored) are matched, and what is left in the middle is a rewrite.  A *change* is the set of
   exponents that moved plus the rewritten middle, each placed relative to the near end, the far end or "inside".
   Changes of the same shape are one *rule kind*; for every exponent a kind moves, the program tries to explain the
   new value as old + c, a·old + c or a·(another old) + c, on every occurrence.
5. A machine whose run is covered by a few kinds that recur gets a draft rule table; the summary numbers (how many
   kinds, how much of the run the top kinds cover, whether new kinds keep appearing late) say why the others resist.

Everything here is observed on one bounded run.  A rule printed here is a conjecture to be proved (by bbtools.symtm,
for example) before it is used.
"""
import argparse
import collections
import fractions
import json
import os
import subprocess
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
EVSNAP = os.environ.get("EVSNAP", "/tmp/ruledraft_evsnap")


def build():
    src = os.path.join(HERE, "evsnap.c")
    if not os.path.exists(EVSNAP) or os.path.getmtime(EVSNAP) < os.path.getmtime(src):
        subprocess.check_call(["gcc", "-O2", "-o", EVSNAP, src])


def evsnap(m, steps, first, last, gap, words=None, every=1, maxbytes=3e8):
    env = dict(os.environ)
    env["WORDS"] = ",".join(words or [])
    env["EVERY"] = str(every)
    txt = subprocess.run([EVSNAP, m, "%d" % steps, str(first), str(last), str(gap), "%d" % maxbytes],
                         capture_output=True, text=True, check=True, env=env).stdout
    evs, halt, end = [], None, None
    for line in txt.splitlines():
        p = line.split(" ", 7)
        if p[0] == "EV":
            evs.append({"n": int(p[1]), "side": p[2], "step": int(p[3]), "state": p[4], "head": int(p[5]),
                        "width": int(p[6]), "cells": p[7] if len(p) > 7 else ""})
        elif p[0] == "HALT":
            halt = int(p[1])
        elif p[0] == "END":
            end = (int(p[1]), int(p[2]))
    return evs, halt, end


def parse_tokens(line):
    toks = []
    for t in line.split():
        if "^" in t:
            w, k = t.split("^")
            toks.append((ord(w) - ord("a"), int(k)))
        else:
            toks.append((t, 1))
    return toks


# ---------------------------------------------------------------- vocabulary and tokens

def primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and w[:d] * (n // d) == w:
            return False
    return True


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def periodic_runs(s, P=12, minrep=3):
    """Maximal stretches s[a:b] of period p (p <= P, at least minrep periods, primitive period), greedy longest first,
    trimmed so they do not overlap."""
    n = len(s)
    arr = np.frombuffer(s.encode(), dtype=np.uint8)
    cands = []
    for p in range(1, P + 1):
        if n <= p:
            break
        eq = np.concatenate(([0], (arr[:-p] == arr[p:]).astype(np.int8), [0]))
        d = np.diff(eq)
        starts = np.nonzero(d == 1)[0]
        ends = np.nonzero(d == -1)[0]          # eq true on [start, end): s[a:end + p] has period p
        keep = (ends - starts + p) >= minrep * p
        for a, e in zip(starts[keep].tolist(), ends[keep].tolist()):
            if primitive(s[a:a + p]):
                cands.append((e + p - a, -p, a, e + p))
    cands.sort(reverse=True)
    taken = np.zeros(n + 1, dtype=np.int8)
    runs = []
    for L, mp, a, b in cands:
        p = -mp
        seg = taken[a:b]
        if not seg.any():
            a2, b2 = a, b
        else:
            fr = np.concatenate(([0], (seg == 0).astype(np.int8), [0]))
            dd = np.diff(fr)
            st = np.nonzero(dd == 1)[0]
            en = np.nonzero(dd == -1)[0]
            if len(st) == 0:
                continue
            k = int(np.argmax(en - st))
            a2, b2 = a + int(st[k]), a + int(en[k])
        if b2 - a2 >= minrep * p:
            taken[a2:b2] = 1
            runs.append((a2, b2, p))
    runs.sort()
    return runs


def choose_vocab(tapes, P=12, minrep=3, maxwords=10):
    """Word classes (canonical rotations) by cells covered, and for each the spelling that covers most."""
    cover = collections.Counter()
    spell = collections.defaultdict(collections.Counter)
    for s in tapes:
        for a, b, p in periodic_runs(s, P, minrep):
            w = s[a:a + p]
            c = canon(w)
            cover[c] += b - a
            for o in range(p):
                spell[c][s[a + o:a + o + p]] += (b - a - o) // p
    vocab = []
    for c, _ in cover.most_common(maxwords):
        vocab.append(spell[c].most_common(1)[0][0])
    return vocab, {canon(w): cover[canon(w)] for w in vocab}


def tokenize(s, vocab, P=12, minrep=3):
    """Tokens (sym, k): sym is an index into vocab for w^k, or a literal string with k = 1."""
    byc = {canon(w): (i, w) for i, w in enumerate(vocab)}
    toks = []

    def lit(x):
        if not x:
            return
        if toks and isinstance(toks[-1][0], str):
            toks[-1] = (toks[-1][0] + x, 1)
        else:
            toks.append((x, 1))

    pos = 0
    for a, b, p in periodic_runs(s, P, minrep):
        c = canon(s[a:a + p])
        if c not in byc:
            continue
        i, w = byc[c]
        o = next(o for o in range(p) if s[a + o:a + o + p] == w)
        k = (b - a - o) // p
        if k < 2:
            continue
        lit(s[pos:a + o])
        toks.append((i, k))
        pos = a + o + k * p
    lit(s[pos:])
    return toks


def tokstr(toks, names, lim=None):
    out = []
    for sym, k in toks[:lim]:
        out.append(sym if isinstance(sym, str) else "%s^%d" % (names[sym], k))
    if lim and len(toks) > lim:
        out.append("...")
    return " ".join(out)


# ---------------------------------------------------------------- comparing consecutive events

NEAR = 8


def place(i, n, side):
    """Position of token i of n, from the event's end: N<j> near (j from the near end), F<j> far, or M (inside)."""
    near = i if side == "L" else n - 1 - i
    far = n - 1 - i if side == "L" else i
    if near < NEAR:
        return "N%d" % near
    if far < NEAR:
        return "F%d" % far
    return "M"


def symname(sym, names):
    return sym if isinstance(sym, str) else names[sym]


def compare(X, Y, side, names):
    """The change from token list X to Y, as (kind key, list of exponent observations)."""
    nx, ny = len(X), len(Y)
    i = 0
    while i < nx and i < ny and X[i][0] == Y[i][0]:
        i += 1
    j = 0
    while j < nx - i and j < ny - i and X[nx - 1 - j][0] == Y[ny - 1 - j][0]:
        j += 1
    moved = []
    for a in list(range(i)) + list(range(nx - j, nx)):
        b = a if a < i else a - nx + ny
        if X[a][1] != Y[b][1]:
            moved.append((place(a, nx, side), a, b))
    mid_x = X[i:nx - j]
    mid_y = Y[i:ny - j]
    key_moved = []
    collapse = len(moved) > 12
    if collapse:
        cnt = collections.Counter((p[0][0], symname(X[p[1]][0], names)) for p in moved)
        key_moved = tuple(sorted(("many", z[0], z[1]) for z in cnt))
    else:
        key_moved = tuple((p[0], symname(X[p[1]][0], names)) for p in moved)
    if mid_x or mid_y:
        where = place(i, nx, side) if i < nx else place(nx - 1, nx, side)
        mx = " ".join(symname(s, names) + ("^*" if not isinstance(s, str) else "") for s, _ in mid_x)
        my = " ".join(symname(s, names) + ("^*" if not isinstance(s, str) else "") for s, _ in mid_y)
        key_mid = (where, mx, my)
    else:
        key_mid = None
    obs = {"moved": [(p[0], X[p[1]][1], Y[p[2]][1]) for p in moved] if not collapse else [],
           "mid": ([k for s, k in mid_x if not isinstance(s, str)], [k for s, k in mid_y if not isinstance(s, str)])}
    # where the change is: token indices of X that changed, as depths from the near end
    idx = [p[1] for p in moved] + list(range(i, nx - j))
    if not idx and (mid_y or nx != ny):
        idx = [min(i, nx - 1)]
    dep = [(a if side == "L" else nx - 1 - a) for a in idx]
    obs["nchg"] = len(idx)
    obs["dmax"] = max(dep) / max(1, nx - 1) if dep else 0.0
    obs["dmin"] = min(dep) if dep else -1
    return (side, key_moved, key_mid), obs


def small(q):
    """A coefficient worth reporting: a fraction with numerator at most 64 and denominator at most 16."""
    q = fractions.Fraction(q)
    return abs(q.numerator) <= 64 and q.denominator <= 16


def fit_affine(xs, ys):
    """y = a x + c with rational a, c, exact on every point; None if none (or fewer than 2 distinct x)."""
    pts = sorted(set(zip(xs, ys)))
    if len(set(x for x, _ in pts)) < 2:
        return None
    (x0, y0), (x1, y1) = pts[0], next(p for p in pts if p[0] != pts[0][0])
    a = fractions.Fraction(y1 - y0, x1 - x0)
    c = y0 - a * x0
    if all(a * x + c == y for x, y in pts):
        return a, c, len(set(x for x, _ in pts))
    return None


def fit_affine2(us, vs, ys):
    """y = a u + b v + c, exact on every point, from three points in general position; None if none."""
    pts = list(dict.fromkeys(zip(us, vs, ys)))
    if len(pts) < 4:
        return None
    import itertools
    for p, q, r in itertools.combinations(pts[:12], 3):
        m = [[p[0], p[1], 1], [q[0], q[1], 1], [r[0], r[1], 1]]
        det = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
               + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
        if det == 0:
            continue
        F = fractions.Fraction

        def solve(col):
            mm = [row[:] for row in m]
            for i in range(3):
                mm[i][col] = (p, q, r)[i][2]
            return F(mm[0][0] * (mm[1][1] * mm[2][2] - mm[1][2] * mm[2][1]) - mm[0][1] * (mm[1][0] * mm[2][2] - mm[1][2] * mm[2][0])
                     + mm[0][2] * (mm[1][0] * mm[2][1] - mm[1][1] * mm[2][0]), det)
        a, b, c = solve(0), solve(1), solve(2)
        if a == 0 or b == 0:
            return None
        if all(a * u + b * v + c == y for u, v, y in pts):
            return a, b, c
        return None
    return None


def big(x):
    s = str(x)
    return s if len(s) <= 15 else "~1e%d" % (len(s.lstrip("-")) - 1) if x > 0 else "−~1e%d" % (len(s) - 2)


def fmt_aff(a, c, var):
    if a == 0:
        return str(c)
    s = var if a == 1 else "%s·%s" % (a, var)
    if c > 0:
        s += " + %s" % big(c)
    elif c < 0:
        s += " − %s" % big(-c)
    return s


def law_for(olds, names, new):
    """Simplest exact law for the values new[i] in terms of the old values olds[name][i]; None if none."""
    n = len(new)
    if len(set(new)) == 1:
        return big(new[0]), 0
    for nm in names:
        f = fit_affine(olds[nm], new)
        if f and f[2] >= 3 and small(f[0]):
            return fmt_aff(f[0], f[1], nm), 1
    if len(names) >= 2 and n >= 4:
        for ai in range(len(names)):
            for bi in range(ai + 1, len(names)):
                f = fit_affine2(olds[names[ai]], olds[names[bi]], new)
                if f and n >= 6 and small(f[0]) and small(f[1]):
                    a, b, c = f
                    s = fmt_aff(a, c, names[ai])
                    s = s.replace(names[ai], "%s %s %s" % (names[ai], "+" if b > 0 else "−",
                                                           names[bi] if abs(b) == 1 else "%s·%s" % (abs(b), names[bi])), 1) \
                        if a != 0 else fmt_aff(b, c, names[bi])
                    return s, 1
    for mod in (2, 3, 4, 6, 8):
        for nm in names:
            xs = olds[nm]
            parts, ok = [], True
            for r in range(mod):
                idx = [i for i in range(n) if xs[i] % mod == r]
                if not idx:
                    continue
                f = fit_affine([xs[i] for i in idx], [new[i] for i in idx])
                if not f or f[2] < 3 or not small(f[0]):
                    ok = False
                    break
                parts.append("%s≡%d: %s" % (nm, r, fmt_aff(f[0], f[1], nm)))
            if ok and len(parts) >= 2 and n >= 3 * len(parts):
                return "by %s mod %d: " % (nm, mod) + ", ".join(parts), 2
    return None


def explain(obslist):
    """Laws for the exponents a kind moves or writes, over all its occurrences."""
    o0 = obslist[0]
    if any(len(o["moved"]) != len(o0["moved"]) or len(o["mid"][0]) != len(o0["mid"][0]) or
           len(o["mid"][1]) != len(o0["mid"][1]) for o in obslist):
        return [], 0
    olds, names = {}, []
    for t, mv in enumerate(o0["moved"]):
        nm = "x%d" % t
        olds[nm] = [o["moved"][t][1] for o in obslist]
        names.append(nm)
    for t in range(len(o0["mid"][0])):
        nm = "y%d" % t
        olds[nm] = [o["mid"][0][t] for o in obslist]
        names.append(nm)
    laws, unexplained = [], 0
    for t, mv in enumerate(o0["moved"][:12]):
        nm = "x%d" % t
        new = [o["moved"][t][2] for o in obslist]
        d = set(b - a for a, b in zip(olds[nm], new))
        if len(d) == 1:
            dd = d.pop()
            laws.append("%s at %s → %s %s %s" % (nm, mv[0], nm, "+" if dd >= 0 else "−", big(abs(dd))))
            continue
        lw = law_for(olds, [nm] + [x for x in names if x != nm], new)
        if lw:
            laws.append("%s at %s → %s" % (nm, mv[0], lw[0]))
        else:
            unexplained += 1
            laws.append("%s at %s → ? (Δ %s..%s)" % (nm, mv[0], big(min(b - a for a, b in zip(olds[nm], new))),
                                                     big(max(b - a for a, b in zip(olds[nm], new)))))
    for t in range(min(len(o0["mid"][1]), 12)):
        new = [o["mid"][1][t] for o in obslist]
        lw = law_for(olds, names, new)
        if lw:
            laws.append("z%d → %s" % (t, lw[0]))
        else:
            unexplained += 1
            laws.append("z%d → ? (%s..%s)" % (t, big(min(new)), big(max(new))))
    return laws, unexplained


def kinds_of(evs, toks, names):
    kinds = collections.OrderedDict()
    seq = []
    last = {}
    for idx, (e, t) in enumerate(zip(evs, toks)):
        s = e["side"]
        if s in last:
            pi = last[s]
            key, obs = compare(toks[pi], t, s, names)
            key = (key[0], evs[pi]["state"], e["state"]) + key[1:]
            obs["steps"] = e["step"] - evs[pi]["step"]
            obs["at"] = (pi, idx)
            kinds.setdefault(key, []).append(obs)
            seq.append((key, pi, idx))
        last[s] = idx
    return kinds, seq


def table(kinds, seq, toks, names, top=12):
    cnt = collections.Counter(k for k, _, _ in seq)
    npairs = len(seq)
    first_half = set(k for k, _, _ in seq[: npairs // 2])
    st = {"pairs": npairs, "kinds": len(cnt),
          "kinds_late_new": sum(1 for k in set(k for k, _, _ in seq[npairs // 2:]) if k not in first_half)}
    tops = cnt.most_common()
    st["cover_top5"] = round(sum(c for _, c in tops[:5]) / max(1, npairs), 3)
    st["cover_top10"] = round(sum(c for _, c in tops[:10]) / max(1, npairs), 3)
    st["cover_rec3"] = round(sum(c for _, c in tops if c >= 3) / max(1, npairs), 3)
    rules = []
    unexpl = 0
    for key, c in tops[:top]:
        side, q0, q1, moved, mid = key
        ex = kinds[key][-1]["at"]
        laws, u = explain(kinds[key])
        if c >= 3:
            unexpl += u
        stp = sorted(set(o["steps"] for o in kinds[key]))
        rules.append({
            "count": c, "side": side, "states": "%s→%s" % (q0, q1),
            "moved": [" ".join(x) for x in moved],
            "rewrite": None if mid is None else {"at": mid[0], "from": mid[1], "to": mid[2]},
            "laws": laws,
            "steps": stp[:3] + (["…"] if len(stp) > 3 else []),
            "example_before": tokstr(toks[ex[0]], names, 24), "example_after": tokstr(toks[ex[1]], names, 24),
        })
    st["unexplained_laws_top"] = unexpl
    return st, rules


def phases(seq, side, minlen=3, memory=4):
    """Indices (into the event list) of phase starts on one side: events after which the kind of change is one not
    seen among the last `memory` changes on that side, kept when the phase that follows lasts minlen changes."""
    ks = [(k, pi, idx) for k, pi, idx in seq if k[0] == side]
    starts = []
    for i in range(len(ks)):
        if i >= memory and ks[i][0] not in [x[0] for x in ks[i - memory:i]]:
            starts.append(i)
    out = []
    for a, b in zip(starts, starts[1:] + [len(ks)]):
        if b - a >= minlen:
            out.append(ks[a][2])
    return out


def draft(m, steps=1e9, nev=20000, gap=4, P=12, keep=False):
    build()
    evs0, halt, end = evsnap(m, steps, 10 ** 18, 10 ** 18, gap)
    total = end[0]
    res = {"machine": m, "steps": int(steps), "events_total": total, "halt": halt, "steps_run": end[1]}
    if halt or total < 40:
        res["verdict"] = "halted" if halt else "too few events"
        return res
    first = max(1, total - nev + 1)
    every = max(1, (total - first + 1) // 40)
    raw, _, _ = evsnap(m, steps, first, total, gap, every=every, maxbytes=1e8)
    vocab, cover = choose_vocab([e["cells"] for e in raw], P)
    vocab = [w for w in vocab if len(w) <= 32][:16]
    names = {i: chr(ord("a") + i) for i in range(len(vocab))}
    res["vocab"] = {names[i]: w for i, w in enumerate(vocab)}
    evs, _, _ = evsnap(m, steps, first, total, gap, words=vocab, maxbytes=2e8)
    toks = [parse_tokens(e["cells"]) for e in evs]
    res["events_used"] = len(evs)
    res["first_event_step"] = evs[0]["step"]
    lit = sum(len(s) for t in toks for s, _ in t if isinstance(s, str))
    res["literal_frac"] = round(lit / sum(e["width"] for e in evs), 4)
    res["width_last"] = evs[-1]["width"]
    res["tokens_first_last"] = [len(toks[0]), len(toks[-1])]
    res["sides"] = dict(collections.Counter(e["side"] for e in evs))
    kinds, seq = kinds_of(evs, toks, names)
    st, rules = table(kinds, seq, toks, names)
    res.update(st)
    res["rules"] = rules
    res["tape_last"] = tokstr(toks[-1], names, 40)
    # phase level: the tapes at phase starts, compared side by side
    ph = {}
    for side in "LR":
        idxs = phases(seq, side)
        if len(idxs) >= 4:
            pe = [evs[i] for i in idxs]
            pt = [toks[i] for i in idxs]
            k2, s2 = kinds_of(pe, pt, names)
            st2, r2 = table(k2, s2, pt, names, top=8)
            st2["phases"] = len(idxs)
            st2["mean_events_per_phase"] = round((idxs[-1] - idxs[0]) / max(1, len(idxs) - 1), 1)
            ph[side] = {"stats": st2, "rules": r2}
    res["phase_level"] = ph
    # locality: how many tokens a visit changes and how deep into the tape the changes reach
    allobs = [o for v in kinds.values() for o in v]
    nch = sorted(o["nchg"] for o in allobs)
    res["changes_median"] = nch[len(nch) // 2]
    res["changes_p90"] = nch[int(0.9 * (len(nch) - 1))]
    res["deep_frac"] = round(sum(1 for o in allobs if o["dmax"] > 0.5) / len(allobs), 3)
    res["far_frac"] = round(sum(1 for o in allobs if o["dmin"] >= 8) / len(allobs), 3)
    res["still_frac"] = round(sum(1 for o in allobs if o["nchg"] == 0) / len(allobs), 3)
    res["verdict"] = verdict(res)
    if keep:
        res["_int"] = {"evs": evs, "toks": toks, "seq": seq, "names": names, "vocab": vocab}
    return res


def verdict(r):
    if r["kinds"] <= 12 and r["cover_rec3"] >= 0.95:
        return "drafted"           # a short table covers the run
    if r["cover_top10"] >= 0.8 and r["kinds_late_new"] <= max(3, r["kinds"] // 10):
        return "mostly"            # most of the run, with rare exceptions
    if r["literal_frac"] > 0.3:
        return "no-words"          # the tape is not made of repeated words at this scale
    if r["kinds_late_new"] > r["kinds"] // 3:
        return "open-ended"        # new kinds of change keep appearing
    return "scattered"             # many kinds, none dominant


def to_md(r):
    L = ["# Draft rule table: `%s`" % r["machine"], ""]
    L.append("Read off the run from blank tape (`tools/ruledraft/ruledraft.py`, %s steps, last %d of %d end events). "
             "Observed, not proved." % ("{:.0e}".format(r["steps"]), r.get("events_used", 0), r["events_total"]))
    L.append("")
    if r.get("halt"):
        L.append("**Halts at step %d.**" % r["halt"])
        return "\n".join(L)
    if "vocab" not in r:
        L.append("Too few events to read a table.")
        return "\n".join(L)
    L.append("**Verdict: %s.** %d pairs of consecutive same-side events, %d kinds of change; the top 5 kinds cover "
             "%.0f%%, the top 10 %.0f%%, kinds seen at least 3 times %.0f%%; %d kinds first appear in the second half. "
             "Literal (non-word) cells: %.1f%%. Tokens per tape: %d → %d." % (
                 r["verdict"], r["pairs"], r["kinds"], 100 * r["cover_top5"], 100 * r["cover_top10"],
                 100 * r["cover_rec3"], r["kinds_late_new"], 100 * r["literal_frac"], *r["tokens_first_last"]))
    L.append("")
    L.append("Words: " + ", ".join("`%s = %s`" % (k, v) for k, v in r["vocab"].items()))
    L.append("")
    L.append("Last tape: `%s`" % r["tape_last"])
    L.append("")
    L.append("| # | count | side, states | exponents moved | rewrite | laws | steps |")
    L.append("|---|---|---|---|---|---|---|")
    for i, ru in enumerate(r["rules"], 1):
        rw = "" if not ru["rewrite"] else "at %s: `%s` → `%s`" % (ru["rewrite"]["at"], ru["rewrite"]["from"] or "∅",
                                                                  ru["rewrite"]["to"] or "∅")
        L.append("| %d | %d | %s %s | %s | %s | %s | %s |" % (
            i, ru["count"], ru["side"], ru["states"], ", ".join(ru["moved"]) or "none", rw,
            "; ".join(ru["laws"]), ", ".join(str(s) for s in ru["steps"])))
    L.append("")
    L.append("Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside.")
    return "\n".join(L)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("machine")
    ap.add_argument("--steps", type=float, default=1e9)
    ap.add_argument("--events", type=int, default=600)
    ap.add_argument("--gap", type=int, default=4)
    ap.add_argument("--json")
    ap.add_argument("--md")
    a = ap.parse_args()
    r = draft(a.machine, a.steps, a.events, a.gap)
    if a.json:
        with open(a.json, "w") as f:
            json.dump(r, f, indent=1)
    md = to_md(r)
    if a.md:
        with open(a.md, "w") as f:
            f.write(md + "\n")
    else:
        print(md)


if __name__ == "__main__":
    main()
