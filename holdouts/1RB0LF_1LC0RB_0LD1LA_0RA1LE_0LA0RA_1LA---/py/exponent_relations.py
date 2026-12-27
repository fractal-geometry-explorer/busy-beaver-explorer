#!/usr/bin/env python3
"""Relations among the exponents at the real uses of the visit rules, and whether the rules preserve them.

Usage (from the repository root; about 35 minutes with the 32 rules, nearly all of it the replay):
    python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/exponent_relations.py [rel|res|min]

1. Replay.  From `0^inf 1 B> 0^inf` (step 1) the run is followed rule by rule: a rule of `lean/VisitRules.lean`
   whose start matches is applied (the rules are theorems, so every configuration met is on the real run), with
   the step counts of the theorems.  The 32 rules of the 5 * 10^9-step file carry the run through 38,090 uses to
   step 10,536,575,943; the configuration there matches no rule start (a new tail again).  With the 26 rules of
   the 10^9-step file it stopped at step 1,842,345,659 after 14,082 uses.
2. Relations.  For each rule (and each shape of the open tape `R`, cut into runs of 101 and of 10) the exponents
   of its uses give: the exponents that never change, the linear relations among the others (exact, by rational
   elimination), residues, least values.  Rules used a handful of times give weak evidence; the counts are printed.
3. The five halting instances of `py/closure_gaps.py` satisfy none of these sets.
4. Preservation.  New instances of each rule start that satisfy its relations (exponents in a box of 40, not
   among the ones seen) are sent through the rule; the end is kept if it is again a rule start with that start's
   relations.  Modes: `rel` constants and linear relations (residues only for rules with 20 or more uses), `res`
   residues everywhere, `min` also the least values seen.

Result (23 December 2026): rel 713 of 761 kept (the same with 26 and with 32 rules: the new rules are used with
exponents far outside the box), res 560 of 600 and min 574 of 613 (26 rules).  The relations are not an invariant:
the ends that fail are at the phase changes, for exponents the run has not shown; and the run itself leaves the
rule starts again at the step above, so no restriction of these starts alone can be closed.
"""
import collections, importlib.util, itertools, json, math, os, random, re, sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("closure_gaps", os.path.join(HERE, "closure_gaps.py"))
cg = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cg)
MODE = sys.argv[1] if len(sys.argv) > 1 else "rel"
BOX = 40

# ---- 1. replay
STEPS = {}
for m in re.finditer(r"theorem (\w+) [^\n]*\n\s+steps \(([^)]*)\)", open(os.path.join(HERE, "..", "lean", "VisitRules.lean")).read()):
    STEPS[m.group(1)] = m.group(2)
def cregex(p):
    r = ""; names = []
    for it in p:
        if it[0] == "rep":
            r += "((?:%s){%d,})" % (it[1], it[3]); names.append((it[2], len(it[1]), it[3]))
        elif it[0] == "end":
            if it[1] == "0^inf": r += "Z"
            else: r += "([01]*Z)"; names.append(("R", 0, 0))
        else: r += re.escape(it[1])
    return re.compile(r), names
rules = []
# the rule table: py/visit_rules.json (name, start, end of each theorem of lean/VisitRules.lean, written with the
# rule file) when it is there, otherwise the 26 rules of the first coverage pass
_RJ = os.path.join(HERE, "visit_rules.json")
RULES = [tuple(r) for r in json.load(open(_RJ))] if os.path.exists(_RJ) else cg.RULES
for n, a, b in RULES:
    pa, pb = cg.parse(a), cg.parse(b)
    rules.append((n, cregex(pa), pb))
def matches(w):
    """all (rule, env) whose start matches w (regex's first parse only)"""
    out = []
    for n, (rx, names), pb in rules:
        m = None
        for pl in range(3):
            for pr in range(3):
                m = rx.fullmatch("Z" + "0" * pl + w[1:-1] + "0" * pr + "Z")
                if m: break
            if m: break
        if m:
            env = {}
            for g, (v, L, c) in zip(m.groups(), names):
                env[v] = g if v == "R" else len(g) // L - c
            out.append((n, env, pb))
    return out
def apply(pb, env):
    w = ""
    for it in pb:
        if it[0] == "rep": w += it[1] * (env[it[2]] + it[3])
        elif it[0] == "end": w += "Z" if it[1] == "0^inf" else env["R"]
        else: w += it[1]
    return cg.norm(w)
def nsteps(n, env):
    return eval(STEPS[n], {}, {k: v for k, v in env.items() if k != "R"})


def replay(limit=2e10):
    w, t, uses = "Z1B>Z", 1, []
    while t < limit:
        ms = matches(w)
        if not ms:
            break
        n, env, pb = max(ms, key=lambda x: nsteps(x[0], x[1]))
        uses.append((n, t, env))
        w, t = apply(pb, env), t + nsteps(n, env)
    return uses, t, w


# ---- 2. relations
RT = re.compile(r"((?:101){2,})|((?:10){2,})|([01])")
def rtok(R):
    """R -> (signature, counts): maximal runs of 101 and of 10 become blocks"""
    sig, cnt = "", []
    for m in RT.finditer(R[:-1]):
        if m.group(1): sig += "(101)^r%d " % len(cnt); cnt.append(len(m.group(1)) // 3)
        elif m.group(2): sig += "(10)^r%d " % len(cnt); cnt.append(len(m.group(2)) // 2)
        else: sig += m.group(3) + " "
    return sig.strip(), cnt
def nullspace(rows):
    """rational solutions c of rows . c = 0 (rows: list of lists), as integer vectors"""
    rows = [[F(x) for x in r] for r in rows]; n = len(rows[0]); piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        rows[r] = [x / rows[r][c] for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0: rows[i] = [a - rows[i][c] * b for a, b in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    out = []
    for f in [c for c in range(n) if c not in piv]:
        v = [F(0)] * n; v[f] = F(1)
        for i, c in enumerate(piv): v[c] = -rows[i][f]
        l = 1
        for x in v: l = l * x.denominator // math.gcd(l, x.denominator)
        out.append([int(x * l) for x in v])
    return out


def key_of(n, env):
    vs = sorted(k for k in env if k != "R")
    vec, names, sig = [env[k] for k in vs], list(vs), ""
    if "R" in env:
        sig, cnt = rtok(env["R"])
        vec += cnt
        names += ["r%d" % i for i in range(len(cnt))]
    return (n, sig), tuple(names), tuple(vec)


def mine(uses):
    inst = collections.defaultdict(list)
    for n, t, env in uses:
        key, names, vec = key_of(n, env)
        inst[key].append((names, vec))
    inv = {}
    for key in sorted(inst, key=lambda k: -len(inst[k])):
        names = inst[key][0][0]
        pts = sorted({p[1] for p in inst[key]})
        const = {names[i]: pts[0][i] for i in range(len(names)) if all(p[i] == pts[0][i] for p in pts)}
        free = [i for i in range(len(names)) if names[i] not in const]
        rels = []
        if free and len(pts) > 1:
            rels = [v for v in nullspace([[p[i] for i in free] + [1] for p in pts]) if any(v[:-1])]
        res = {}
        for i in free:
            for mod in (12, 6, 4, 3, 2):
                cl = sorted({p[i] % mod for p in pts})
                if len(cl) < mod and len(pts) >= 2 * len(cl):
                    res[names[i]] = (mod, cl)
                    break
        inv[key] = dict(names=names, n=len(pts), const=const, free=[names[i] for i in free], rels=rels, res=res,
                        mins={names[i]: min(p[i] for p in pts) for i in free}, pts=pts)
        print(f"{key[0]} [{key[1] or 'closed tape'}]: {len(pts)} distinct instances; fixed {const}; "
              f"free {[names[i] for i in free]}")
        for v in rels:
            print("     relation:", " + ".join(f"{c}*{names[i]}" for c, i in zip(v, free) if c) + f" + {v[-1]} = 0")
        for k, (mod, cl) in res.items():
            print(f"     {k} mod {mod} in {cl}")
    return inv


# ---- 3, 4. the halting instances; preservation
def ok(key, names, vec, mode=MODE):
    I = INV.get(key)
    if I is None or tuple(names) != tuple(I["names"]): return False
    d = dict(zip(names, vec))
    if any(d[k] != c for k, c in I["const"].items()): return False
    fv = [d[k] for k in I["free"]]
    if any(sum(c * x for c, x in zip(v, fv)) + v[-1] != 0 for v in I["rels"]): return False
    if not I["free"]: return True
    if mode == "min" and any(d[k] < I["mins"][k] for k in I["free"]): return False
    if mode in ("res", "min") or I["n"] >= 20:
        if any(d[k] % mod not in cl for k, (mod, cl) in I["res"].items()): return False
    return True
def member(w):
    """the keys whose invariant holds at configuration w"""
    out = []
    for n, env, pb in matches(w):
        key, names, vec = key_of(n, env)
        if ok(key, names, vec):
            out.append(key)
    return out
def build(key, d):
    n, sig = key
    pa = next(cg.parse(a) for m, a, b in RULES if m == n)
    R = "".join({"(101)": "101", "(10)": "10"}[t.split("^")[0]] * d[t.split("^")[1]] if "^" in t else t for t in sig.split()) + "Z"
    w = ""
    for it in pa:
        if it[0] == "rep": w += it[1] * (d[it[2]] + it[3])
        elif it[0] == "end": w += "Z" if it[1] == "0^inf" else R
        else: w += it[1]
    return cg.norm(w)


def main():
    global INV
    random.seed(1)
    uses, t, w = replay()
    print(f"{len(uses):,} rule uses to step {t:,}; the configuration there ({len(w) - 3:,} cells) matches no rule start")
    INV = mine(uses)
    tot = collections.Counter(); bad = collections.defaultdict(list)
    for key, I in INV.items():
        names, free = I["names"], I["free"]
        seen = set(I["pts"]); cands = []
        if not free: continue
        lo = [I["mins"][k] if MODE == "min" else 0 for k in free]
        space = itertools.product(*[range(l, l + BOX + 1) for l in lo])
        if len(free) >= 4: space = (tuple(random.randint(l, l + BOX) for l in lo) for _ in range(3000000))
        for fv in space:
            d = dict(I["const"]); d.update(zip(free, fv)); vec = tuple(d[k] for k in names)
            if vec in seen or not ok(key, names, vec): continue
            cands.append(d)
            if len(cands) >= 400: break
        for d in cands:
            w = build(key, d)
            ms = [(n, env, pb) for n, env, pb in matches(w) if n == key[0]]
            if not ms: tot[key, "start does not parse"] += 1; continue
            n, env, pb = ms[0]
            w2 = apply(pb, env); mem = member(w2)
            tot[key, "kept" if mem else ("end matches a start, relations fail" if matches(w2) else "end matches no start")] += 1
            if not mem and len(bad[key]) < 2: bad[key].append((d, w2[:120]))
    keys = sorted({k for k, _ in tot}, key=str)
    K = L = 0
    for key in keys:
        c = {r: tot[key, r] for r in ("kept", "end matches a start, relations fail", "end matches no start", "start does not parse") if tot[key, r]}
        print(key[0], f"[{key[1] or 'closed tape'}]", c)
        K += tot[key, "kept"]; L += sum(c.values()) - tot[key, "kept"]
    print(MODE, "kept", K, "not kept", L)
    for key in keys:
        for d, w2 in bad.get(key, []): print("  e.g.", key[0], d, "->", w2)
    H = ["ZE>1" + "101" * (v1 + 2) + "0" + "10" * 3 + "11" + "101" * 2 + "0" + "10" * 3 + "Z" for v1 in (0, 1, 2, 3, 7)]
    print("halting instances inside the set:", sum(1 for w in H if member(w)), "of 5")


if __name__ == "__main__":
    main()
