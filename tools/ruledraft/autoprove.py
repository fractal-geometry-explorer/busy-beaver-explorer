#!/usr/bin/env python3
"""Prove in Lean the visit-to-visit rules that the draft rule table observes, for every exponent value.

    python3 autoprove.py MACHINE [--steps 1e9] [--events 20000] [--max-rules 12] [--write] [--check]

For each group of consecutive same-side visits with the same word sequence before and the same after (the finest
kind of ruledraft.py), the exponents are anti-unified over all occurrences: an exponent equal in every occurrence
stays a constant, one that varies becomes a variable v (written v + its smallest observed value), and an exponent
after the visit must be a constant or an exponent before plus a constant.  The two tapes, with the head on the end
cell in its observed state and blank tape beyond, go to `bbtools.symtm.prove`, which runs the machine symbolically
(single steps and shift rules) from the first to the second and writes a Lean theorem with an `rfl`/`cross`/`omega`
proof.  Groups whose run does not reach the stated end, or needs a case split, are reported and skipped.

With --write the theorems go to holdouts/<machine>/lean/VisitRules.lean; with --check that file is compiled with
the shared library (tools/lean/check.sh).  Lean is the judge: a theorem that compiles holds for every value of its
variables.  Prints one JSON line with the rules proved and the share of observed visits they cover.
"""
import argparse
import collections
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(REPO, "tools", "py"))

import ruledraft  # noqa: E402
from bbtools import symtm  # noqa: E402


def group_pairs(evs, toks):
    groups = collections.OrderedDict()
    last = {}
    for idx, e in enumerate(evs):
        s = e["side"]
        if s in last:
            pi = last[s]
            key = (s, evs[pi]["state"], e["state"], tuple(x for x, _ in toks[pi]), tuple(x for x, _ in toks[idx]))
            groups.setdefault(key, []).append((pi, idx))
        last[s] = idx
    return groups


def anti_unify(key, occ, toks, mod=1, frame=0):
    """Symbolic before/after token lists.  An exponent is an int, or (var, offset, mod): the values mod·var + offset.
    Before: equal in every occurrence -> int (or, with frame = M > 0 and the same value after, a frame variable
    M·f + r: the rule is then claimed for every such value); otherwise a variable whose values must all be congruent
    mod `mod`.  After: an int, or (var, delta, 'rel'): that variable's exponent before plus delta.  None if the
    occurrences do not fit."""
    before = [[k for _, k in toks[a]] for a, _ in occ]
    after = [[k for _, k in toks[b]] for _, b in occ]
    nb, na = len(before[0]), len(after[0])
    same_after = {}
    if key[3] == key[4]:
        for i in range(nb):
            if all(o1[i] == o2[i] for o1, o2 in zip(before, after)):
                same_after[i] = True
    bexp = []
    for i in range(nb):
        vals = [o[i] for o in before]
        if len(set(vals)) == 1:
            if frame and i in same_after and vals[0] >= 2 and not isinstance(key[3][i], str):
                bexp.append(("f%d" % i, vals[0], frame))
            else:
                bexp.append(vals[0])
        else:
            if len(set(v % mod for v in vals)) != 1:
                return None
            bexp.append(("v%d" % i, min(vals), mod))
    aexp = []
    for j in range(na):
        vals = [o[j] for o in after]
        if len(set(vals)) == 1 and (j >= nb or isinstance(bexp[j], int) or key[3] != key[4]):
            aexp.append(vals[0])
            continue
        best = None
        for i in sorted(range(nb), key=lambda i: abs(i - j)):
            if isinstance(bexp[i], int):
                continue
            d = set(o2[j] - o1[i] for o1, o2 in zip(before, after))
            if len(d) == 1:
                best = (bexp[i][0], d.pop(), "rel")
                break
        if best is None:
            if len(set(vals)) == 1:
                aexp.append(vals[0])
                continue
            return None
        aexp.append(best)
    return list(zip(key[3], bexp)), list(zip(key[4], aexp))


def expr(e, extra=0):
    if isinstance(e, int):
        return str(e + extra)
    v, c, md = e[:3]
    c += extra
    t = v if md == 1 else "%d*%s" % (md, v)
    return t if c == 0 else ("%s+%d" % (t, c) if c > 0 else "%s-%d" % (t, -c))


def tape_str(sym_toks, vocab, side, state):
    """symtm configuration with the head on the end cell of `side` in `state`."""
    parts = []
    for sym, e in sym_toks:
        if isinstance(sym, str):
            parts.append(("lit", sym))
        else:
            parts.append(("rep", vocab[sym], e))

    def render(ps):
        out = []
        for p in ps:
            if p[0] == "lit":
                out.append(" ".join(p[1]))
            else:
                out.append("(%s)^%s" % (p[1], expr(p[2])))
        return " ".join(x for x in out if x)

    S = state
    if side == "L":
        return "0^inf %s> %s 0^inf" % (S, render(parts))
    last = parts[-1]
    if last[0] == "lit":
        body = parts[:-1] + ([("lit", last[1][:-1])] if len(last[1]) > 1 else [])
        cell = last[1][-1]
    else:
        w, e = last[1], last[2]
        if isinstance(e, int):
            if e < 1:
                return None
            body = parts[:-1] + ([("rep", w, e - 1)] if e > 1 else [])
        else:
            if e[1] < 1:
                return None
            body = parts[:-1] + [("rep", w, (e[0], e[1] - 1, e[2]))]
        if len(w) > 1:
            body.append(("lit", w[:-1]))
        cell = w[-1]
    return "0^inf %s %s> %s 0^inf" % (render(body), S, cell)


def try_prove(m, key, occ, au, vocab, npairs, num):
    b, a = au
    name = "visit_%s_%d" % (key[0], num)
    obs_min = {x[1][0]: (x[1][1], x[1][2]) for x in b if not isinstance(x[1], int)}
    need = {}   # smallest offset each variable needs so that every exponent after is >= 0
    for _, e in a:
        if not isinstance(e, int):
            need[e[0]] = max(need.get(e[0], 0), -e[1])
    err, start, end = "", "", ""
    for cap in (2, 6, None):   # small offsets first (a more general rule), then the observed minimums
        off = {}
        for v, (c, md) in obs_min.items():
            if cap is None:
                o = c
            else:
                o = c % md + md * min(c // md, cap)
                while o < need.get(v, 0):
                    o += md
            off[v] = (o, md)
        bb = [(s, e if isinstance(e, int) else (e[0],) + off[e[0]]) for s, e in b]
        aa = [(s, e if isinstance(e, int) else (e[0], off[e[0]][0] + e[1], off[e[0]][1])) for s, e in a]
        start = tape_str(bb, vocab, key[0], key[1])
        end = tape_str(aa, vocab, key[0], key[2])
        if not start or not end:
            err = "end cell inside a repeat that may be empty"
            continue
        doc = "Visit rule %s (%d of %d observed consecutive %s-end visits): `%s` to `%s`." % (
            name, len(occ), npairs, key[0], start, end)
        try:
            th, fin = symtm.prove(m, name, start, end, doc=doc, rotate=True, max_moves=200000)
            return th, "", start, end
        except Exception as e:  # ProofError and the like: try larger offsets, then report
            err = str(e)[:200]
    return None, err, start, end


def machine_ns(m):
    p = os.path.join(REPO, "holdouts", m, "lean", "Machine.lean")
    if not os.path.exists(p):
        return None
    t = open(p).read()
    r = re.search(r"^namespace (\S+)", t, re.M)
    return r.group(1) if r else None


def window_rule(m, pair, toks, evs, vocab, md, cap=2, max_tokens=40, split=False, max_whole=16):
    """Try to prove the rule generalising one observed pair (a, b) of consecutive same-side visits: the tokens from
    the visited end up to the deepest one the run needs are explicit (word exponents become md·v + c with c the
    observed value's residue plus at most `cap` periods), the rest of the tape is an unknown context, or blank once
    the window holds the whole tape.  Returns (theorem, rule) or (None, reason)."""
    a, b = pair
    side = evs[a]["side"]
    X, Y = toks[a], toks[b]
    if side == "R":
        X, Y = X[::-1], Y[::-1]   # work from the visited end
    nx, ny = len(X), len(Y)
    i = 0
    while i < nx and i < ny and X[i][0] == Y[i][0]:
        i += 1
    j = 0
    while j < nx - i and j < ny - i and X[nx - 1 - j][0] == Y[ny - 1 - j][0]:
        j += 1
    shift = ny - nx
    deepest = max([t for t in range(nx) if t < i and X[t][1] != Y[t][1]] + [i + (nx - i - j) - 1, -1])
    for t in range(nx - j, nx):
        if X[t][1] != Y[t + shift][1]:
            deepest = max(deepest, t)
    P = min(nx, max(1, deepest + 2))
    err = ""
    while True:
        whole = P >= nx
        if (not whole and P > max_tokens) or (whole and nx > max_whole):
            return None, err or "window too long (%d tokens)" % P
        bspec, aspec = [], []
        for t in range(P):
            s, k = X[t]
            if isinstance(s, str):
                bspec.append((s, k))
            elif k >= 2:
                bspec.append((s, ("v%d" % t, k % md + md * min(k // md, cap), md, k)))
            else:
                bspec.append((s, k))
        Pa = P + shift if (P > i + (nx - i - j) - 1 or whole) else None
        if Pa is None or Pa < 0:
            P += 1
            continue
        if whole:
            Pa = ny
        ok = True
        for t in range(Pa):
            s, k = Y[t]
            src_t = t if t < i else (t - shift if t >= ny - j else None)
            if src_t is not None and 0 <= src_t < P and not isinstance(bspec[src_t][1], int):
                v = bspec[src_t][1]
                d = k - v[3]
                aspec.append((s, (v[0], v[1] + d, v[2])))
                if v[1] + d < 0:
                    ok = False
            else:
                aspec.append((s, k))
        if not ok:
            return None, "negative exponent after"
        bt = [(s, e if isinstance(e, int) else e[:3]) for s, e in bspec]
        at = aspec
        if side == "R":
            bt, at = bt[::-1], at[::-1]
        start = render_cfg(bt, vocab, side, evs[a]["state"], whole, split)
        end = render_cfg(at, vocab, side, evs[b]["state"], whole, split)
        if not start or not end:
            return None, "end cell inside a repeat that may be empty"
        try:
            th, fin = symtm.prove(m, "rule", start, end, rotate=True, max_moves=200000)
            return th, {"side": side, "q0": evs[a]["state"], "q1": evs[b]["state"], "P": P, "whole": whole,
                        "bspec": bspec, "aspec": aspec, "start": start, "end": end}
        except Exception as e:
            err = str(e)
            if "TouchContext" in err and not whole:
                P += 1
                continue
            return None, err[:200]


def render_cfg(sym_toks, vocab, side, state, whole, split=False):
    """symtm configuration.  A variable exponent md·v + c of word w is written (w)^md*v+c, or with split=True as
    (w^md)^v followed by c literal copies of w (shift rules then cross whole periods)."""
    items = []   # ("rep", word, var) | ("cells", str)

    def cells(s):
        if not s:
            return
        if items and items[-1][0] == "cells":
            items[-1] = ("cells", items[-1][1] + s)
        else:
            items.append(("cells", s))

    for sym, e in sym_toks:
        if isinstance(sym, str):
            cells(sym)
            continue
        w = vocab[sym]
        if isinstance(e, int):
            if e >= 6:
                items.append(("rep", w, str(e)))
            else:
                cells(w * e)
        else:
            v, c, md = e[:3]
            if c < 0:
                return None
            if split == "back":
                items.append(("rep", w * md, v))
                cells(w * c)
            elif split == "front":
                cells(w * c)
                items.append(("rep", w * md, v))
            elif split == "both":
                r, q = c % md, c // md
                f = md * (q // 2)
                cells(w * f)
                items.append(("rep", w * md, v))
                cells(w * (c - f))
            else:
                items.append(("rep", w, expr((v, c, md))))

    def render(its):
        out = []
        for it in its:
            out.append(" ".join(it[1]) if it[0] == "cells" else "(%s)^%s" % (it[1], it[2]))
        return " ".join(x for x in out if x)

    far = "0^inf" if whole else ("R" if side == "L" else "L")
    if side == "L":
        return "0^inf %s> %s %s" % (state, render(items), far)
    if not items or items[-1][0] != "cells":
        return None
    body = items[:-1] + ([("cells", items[-1][1][:-1])] if len(items[-1][1]) > 1 else [])
    return "%s %s %s> %s 0^inf" % (far, render(body), state, items[-1][1][-1])


def matches(rule, pair, toks, evs):
    """Does the proved rule apply to this observed pair (its start pattern fits the tape before)?"""
    a, b = pair
    if evs[a]["side"] != rule["side"] or evs[a]["state"] != rule["q0"] or evs[b]["state"] != rule["q1"]:
        return False
    X = toks[a] if rule["side"] == "L" else toks[a][::-1]
    P = rule["P"]
    if len(X) < P or (rule["whole"] and len(X) != P):
        return False
    for t in range(P):
        s, k = X[t]
        rs, e = rule["bspec"][t]
        if s != rs:
            return False
        if isinstance(e, int):
            if k != e:
                return False
        else:
            _, c, md, _ = e
            if k < c or (k - c) % md:
                return False
    return True


def autoprove(m, steps=1e9, nev=20000, max_rules=16, max_tokens=40, time_budget=900, min_occ=3):
    t0 = time.time()
    r = ruledraft.draft(m, steps, nev, keep=True)
    if "_int" not in r:
        return {"machine": m, "proved": [], "note": r.get("verdict"), "pairs": 0, "covered": 0, "cover": 0}
    it = r["_int"]
    evs, toks, vocab, seq = it["evs"], it["toks"], it["vocab"], it["seq"]
    pairs = [(pi, idx) for _, pi, idx in seq]
    kinds = collections.Counter(k for k, _, _ in seq)
    by_kind = collections.defaultdict(list)
    for k, pi, idx in seq:
        by_kind[k].append((pi, idx))
    proved, failed = [], []
    covered = set()
    for k, c in kinds.most_common():
        if len(proved) >= max_rules or time.time() - t0 > time_budget or c < min_occ:
            break
        todo = [p for p in by_kind[k] if p not in covered]
        tries = 0
        while len(todo) >= min_occ and tries < 3 and len(proved) < max_rules and time.time() - t0 < time_budget:
            tries += 1
            pair = todo[len(todo) // 2]
            th, rule, errs = None, "", []
            for md in (1, 2, 3, 4, 6):
                for sp, cap in ((False, 2), ("back", 2), ("front", 2), ("both", 4)):
                    th, rule = window_rule(m, pair, toks, evs, vocab, md, cap=cap, max_tokens=max_tokens, split=sp)
                    if th:
                        break
                    errs.append("md %d %s: %s" % (md, sp or "", rule))
                if th:
                    break
            if not th:
                failed.append({"kind_count": c, "why": "; ".join(errs)})
                break
            hit = [p for p in pairs if p not in covered and matches(rule, p, toks, evs)]
            if pair not in hit:
                failed.append({"kind_count": c, "why": "proved rule does not match its own example"})
                break
            if len(hit) < min_occ:
                failed.append({"kind_count": c, "why": "the proved rule applies to only %d observed visits" % len(hit)})
                break
            name = "visit_%s_%d" % (rule["side"], len(proved) + 1)
            th = th.replace("theorem rule ", "theorem %s " % name, 1)
            doc = "/-- Visit rule: `%s` to `%s` (applies to %d of the %d observed consecutive same-end visits). -/\n" % (
                rule["start"], rule["end"], len(hit), len(pairs))
            proved.append({"name": name, "count": len(hit), "start": rule["start"], "end": rule["end"],
                           "lean": doc + th if not th.lstrip().startswith("/--") else th})
            covered.update(hit)
            todo = [p for p in todo if p not in covered]
    return {"machine": m, "pairs": len(pairs), "covered": len(covered), "cover": round(len(covered) / max(1, len(pairs)), 4),
            "proved": proved, "failed": failed[:12], "seconds": round(time.time() - t0, 1),
            "verdict": r["verdict"], "kinds": len(kinds)}


def write_and_check(res, check=True, options=""):
    m = res["machine"]
    ns = machine_ns(m)
    if not ns or not res["proved"]:
        return None
    d = os.path.join(REPO, "holdouts", m, "lean")
    doc = ("Visit-to-visit rules of %s, generated by `tools/ruledraft/autoprove.py` (batch decode pass): each takes "
           "the tape at one visit of the head to an end cell to the tape at the next visit to that end, for every "
           "value of the variables. Together they cover %d of %d consecutive same-side visits observed in the last "
           "visits of 10^9 steps from blank tape. Do not edit by hand." % (m, res["covered"], res["pairs"]))
    txt = symtm.rules_file("Machine", ns, [p["lean"] for p in res["proved"]], doc)
    txt = txt.replace("\nnamespace ", "\nset_option maxHeartbeats 2000000\n" + options + "\nnamespace ", 1)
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
    ap.add_argument("--events", type=int, default=20000)
    ap.add_argument("--max-rules", type=int, default=16)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--json")
    a = ap.parse_args()
    res = autoprove(a.machine, a.steps, a.events, a.max_rules)
    if a.write:
        ok = write_and_check(res, a.check)
        if ok is not None:
            res["lean_ok"] = ok[0]
            if not ok[0]:
                res["lean_log"] = ok[1]
    out = {k: v for k, v in res.items()}
    out["proved"] = [{k: v for k, v in p.items() if k != "lean"} for p in res["proved"]]
    if a.json:
        with open(a.json, "w") as f:
            json.dump(out, f, indent=1)
    print(json.dumps(out))


if __name__ == "__main__":
    main()
