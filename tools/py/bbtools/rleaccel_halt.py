"""Lean certificate of a halt found by `rleaccel_rec.py`: the run from blank tape to the halt, checked in Lean.

`rleaccel_lean.py` already writes every rule of a recorded run as a Lean theorem (`r<i>_iter`: the cycle `k` times,
for all run lengths).  What was missing for a halt is the run itself: which configuration the simulator is in when
it applies a rule, every block and chain step in between, and the halt at the end.  This module writes that as a
check that Lean evaluates:

* `Rules.lean`: the rules (`rleaccel_lean.Writer`, unchanged);
* `Halt.lean`: each additive rule as data (`TM.MR.Rule` of `tools/lean/TM/MacroRun.lean`) with its soundness
  `RuleOK` proved from its `r<i>_iter` theorem, the list of rules, and the theorem `halts : HaltsFromBlank`, from
  `TM.MR.runC_sound` and one evaluation of the checked macro run (`native_decide`, or the kernel with `--kernel`).

The macro run in Lean (`TM.MR.mstep`) is the same algorithm as `RecSim.basic` plus jumps, re-implemented in Lean
and proved: every move is a run of the machine.  `mirror_run` below is its Python twin (same moves, same order), so
the number of moves the Lean check needs is known, and a run the Lean check would not finish is reported before
Lean is started.  The Python run that found the halt and its rules are not trusted: Lean checks the rules (as
theorems) and the run (by evaluation).

Additive and affine (multiplying) rules are used.  Not covered yet (the rule is left out; the Lean run then takes
plain moves through those cycles): rules with residue conditions, Collatz and order-split rules (a recorded run
proves none of these), and rules whose Lean proof `rleaccel_lean` could not write.  See
holdouts/recent-proofs/followup/halt-certificates.md (all 63 known halters that rleaccel_rec reaches are certified).

usage: python3 -m bbtools.rleaccel_halt MACHINE K MAX_MACRO OUTDIR [NS] [--affine=exp|all|off] [--kernel]
       [--check] [--exclude=I,J] [--max-moves=N] [--plain=N]
       (K as for rleaccel_rec: 2, 2b, 2b2; --check also compiles the Lean files; --exclude leaves rules out, for a
       rule whose Lean proof is too costly: the run then takes plain moves through its cycles; a run that halts in
       at most --plain moves (default 2*10^6, 0 = never) without rules is certified without them)
"""
import math
import os
import subprocess
import sys

try:
    from .rleaccel import INF, Lin
    from .rleaccel_rec import RecSim, parse_k
    from .rleaccel_lean import Writer, LeanFail, STATES, word
    from .leangen import machine_lean
    from .machine import Machine
except ImportError:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from rleaccel import INF, Lin  # noqa: E402
    from rleaccel_rec import RecSim, parse_k  # noqa: E402
    from rleaccel_lean import Writer, LeanFail, STATES, word  # noqa: E402
    from leangen import machine_lean  # noqa: E402
    from machine import Machine  # noqa: E402

LRUN_FUEL = 100000      # steps inside one window (a block move)
PLAIN_MOVES = 2000000   # a run that halts within this many moves with no rule is certified with no rule


class CertFail(Exception):
    pass


# ---------------------------------------------------------------------------------------------------- rule data
def rule_data(w, proof):
    """The `TM.MR.Rule` of one recorded additive rule: dict with q, d, car, lw, lb, rw, rb, vars (all as Python
    values; words are tuples of 0/1 nearest the head first)."""
    rule, start, events, end = proof
    spec, consts, mins, deltas = rule[:4]
    aff = rule[8] if len(rule) > 8 else None
    if len(rule) > 7 and rule[7] is not None:
        raise CertFail("residue condition")
    q, d, L, R = start
    qq, b = w.split(q)
    car = ()
    if b is not None:
        car = tuple(c for blk in b for c in (w.bits(blk)[::-1] if d == 1 else w.bits(blk)))
    nv = 0
    sides = []
    for runs, right in ((L, False), (R, True)):
        bottom = False
        if runs and runs[0][1] == INF:
            bottom, runs = True, runs[1:]
        out = []
        for s, c in runs:
            bits = w.bits(s)
            wd = tuple(bits if right else bits[::-1])
            if isinstance(c, Lin):
                if c.c != 0 or c.a != {nv: 1}:
                    raise CertFail("window count %r" % (c,))
                out.append((wd, ("v", nv)))
                nv += 1
            elif c == INF:
                raise CertFail("INF above the bottom")
            else:
                out.append((wd, ("c", c)))
        sides.append((out[::-1], bottom))      # nearest first
    if nv != len(mins):
        raise CertFail("variables")
    if aff is not None:
        rows, b = aff[0], aff[1]
        ctr, nxt = [], []
        for v in range(nv):
            const = sum(a * mins[u] for u, a in rows[v].items()) + b[v] - mins[v]
            if const < 0:
                if rows[v] != {v: 1}:
                    raise CertFail("affine row below its minimum")
                ctr.append((v, -const))
                nxt.append(("ctr", -const))
            else:
                nxt.append(("lin", dict(rows[v]), const))
        return dict(q=qq, d=d, car=car, lw=sides[0][0], lb=sides[0][1], rw=sides[1][0], rb=sides[1][1],
                    mins=list(mins), ctr=ctr, nxt=nxt, aff=True)
    vs = []
    for v in range(nv):
        dl = deltas[v]
        vs.append((mins[v], -dl if dl < 0 else 0, dl if dl > 0 else 0))
        if dl < 0 and mins[v] + dl < 0:
            raise CertFail("minimum below the decrease")
    return dict(q=qq, d=d, car=car, lw=sides[0][0], lb=sides[0][1], rw=sides[1][0], rb=sides[1][1], vars=vs)


# ---------------------------------------------------------------------------------------------- the Python twin
def pop_ok(s):
    return not (s and s[0][1] == 0)


def popB(K, s):
    if not s:
        return (0,) * K, []
    wd, n = s[0]
    if n == 0:
        return wd, s[1:]
    return wd, (s[1:] if n == 1 else [(wd, n - 1)] + s[1:])


def pushN(wd, n, s):
    if not s:
        return [] if not any(wd) else [(wd, n)]
    w2, m = s[0]
    if w2 == wd:
        return [(w2, n + m)] + s[1:]
    return [(wd, n)] + s


def lrun(T, fuel, l, r, q):
    """T[(q, bit)] = (write, dir +1/-1, next) or None.  l, r lists (nearest first).  Returns ('R', n, l, q),
    ('L', n, r, q), ('halt',) or None."""
    l, r = list(l), list(r)
    n = 0
    while True:
        if not r:
            return ("R", n, l, q)
        if fuel == 0:
            return None
        fuel -= 1
        a = r[0]
        t = T[(q, a)]
        if t is None:
            return ("halt",)
        wr, dr, s = t
        n += 1
        if dr == 1:
            l = [wr] + l
            r = r[1:]
        else:
            if not l:
                return ("L", n, [wr] + r[1:], s)
            r = [l[0], wr] + r[1:]
            l = l[1:]
        q = s


def cnt_ev(xs, c):
    return c[1] if c[0] == "c" else (xs[c[1]] if c[1] < len(xs) else 0)


def inst(xs, ws):
    return [(wd, cnt_ev(xs, c)) for wd, c in ws]


def grab(ws, s):
    acc = []
    if len(s) < len(ws):
        return None
    for (wd, c), (w2, m) in zip(ws, s):
        if wd != w2:
            return None
        if c[0] == "v":
            acc.append((c[1], m))
    return acc, s[len(ws):]


def v_start(v, k, n):
    mn, dec, inc = v
    return n + mn if dec == 0 else n + (mn - dec) + dec * k


def v_fin(v, k, n):
    mn, dec, inc = v
    return n + mn + inc * k if dec == 0 else n + (mn - dec)  # (inc = 0: n + mn, the same value)


def plan(vs, xs):
    ps = list(zip(vs, xs))
    if any(x < v[0] for v, x in ps):
        return None
    ks = [(x - v[0]) // v[1] + 1 for v, x in ps if v[1] != 0]
    if not ks:
        return None
    k = min(ks)
    ns = [(x - v[0]) if v[1] == 0 else x - (v[0] - v[1]) - v[1] * k for v, x in ps]
    return k, ns


def try_rule(r, c):
    q, d, car, L, R = c
    if (q, d, car) != (r["q"], r["d"], r["car"]):
        return None
    gl, gr = grab(r["lw"], L), grab(r["rw"], R)
    if gl is None or gr is None:
        return None
    (pl, restL), (pr, restR) = gl, gr
    if (r["lb"] and restL) or (r["rb"] and restR):
        return None
    ps = pl + pr
    nv = len(r["vars"])

    def lookup(i):
        for a, b in ps:
            if a == i:
                return b
        return 0
    xs = [lookup(i) for i in range(nv)]
    p = plan(r["vars"], xs)
    if p is None:
        return None
    k, ns = p
    st = [v_start(r["vars"][i], k, ns[i] if i < len(ns) else 0) for i in range(nv)]
    if L != inst(st, r["lw"]) + restL or R != inst(st, r["rw"]) + restR:
        return None
    fn = [v_fin(r["vars"][i], k, ns[i] if i < len(ns) else 0) for i in range(nv)]
    return (q, d, car, inst(fn, r["lw"]) + restL, inst(fn, r["rw"]) + restR)


def a_pow(r, k, ns):
    """r<i>_pow: the lengths above the minimums after k cycles."""
    ns = list(ns)
    for _ in range(k):
        new = []
        for v, t in enumerate(r["nxt"]):
            if t[0] == "ctr":
                new.append(max(ns[v] - t[1], 0))
            else:
                new.append(sum(a * ns[u] for u, a in t[1].items()) + t[2])
        ns = new
    return ns


def try_arule(r, c):
    q, d, car, L, R = c
    if (q, d, car) != (r["q"], r["d"], r["car"]):
        return None
    gl, gr = grab(r["lw"], L), grab(r["rw"], R)
    if gl is None or gr is None:
        return None
    (pl, restL), (pr, restR) = gl, gr
    if (r["lb"] and restL) or (r["rb"] and restR):
        return None
    ps = pl + pr
    nv = len(r["mins"])

    def lookup(i):
        for a, b in ps:
            if a == i:
                return b
        return 0
    xs = [lookup(i) for i in range(nv)]
    if any(x < m for m, x in zip(r["mins"], xs)) or not r["ctr"]:
        return None
    k = min((xs[v] - r["mins"][v]) // c for v, c in r["ctr"])
    ns = [x - m for x, m in zip(xs, r["mins"])]
    if k < 1:
        return None
    st = [n + m for n, m in zip(ns, r["mins"])]
    if L != inst(st, r["lw"]) + restL or R != inst(st, r["rw"]) + restR:
        return None
    fn = [n + m for n, m in zip(a_pow(r, k, ns), r["mins"])]
    return (q, d, car, inst(fn, r["lw"]) + restL, inst(fn, r["rw"]) + restR)


def chain(T, K, c):
    q, d, car, L, R = c
    m = len(car)
    if d == 1:
        if not R:
            return None
        wd, n = R[0]
        if not (n >= 1 and len(wd) == K):
            return None
        res = lrun(T, LRUN_FUEL, car, wd, q)
        if res is None or res[0] != "R" or res[3] != q or tuple(res[2][:m]) != car:
            return None
        return (q, 1, car, pushN(tuple(res[2][m:]), n, L), R[1:])
    if not L:
        return None
    wd, n = L[0]
    if not (wd and n >= 1 and len(wd) == K):
        return None
    res = lrun(T, LRUN_FUEL, wd[1:], (wd[0],) + car, q)
    if res is None or res[0] != "L" or res[3] != q or tuple(res[2][:m]) != car:
        return None
    return (q, -1, car, L[1:], pushN(tuple(res[2][m:]), n, R))


def bmove(T, K, c):
    q, d, car, L, R = c
    if not (pop_ok(L) and pop_ok(R)):
        return "stuck"
    m = len(car)
    if d == 1:
        b, sR = popB(K, R)
        l, r, sL = car, b, L
    else:
        b, sL = popB(K, L)
        if not b:
            return "stuck"
        l, r, sR = b[1:], (b[0],) + car, R
    res = lrun(T, LRUN_FUEL, l, r, q)
    if res is None:
        return "stuck"
    if res[0] == "halt":
        return "halt"
    if res[0] == "R":
        _, n, l2, q2 = res
        return (q2, 1, tuple(l2[:m]), pushN(tuple(l2[m:]), 1, sL), sR)
    _, n, r2, q2 = res
    return (q2, -1, tuple(r2[:m]), sL, pushN(tuple(r2[m:]), 1, sR))


def mstep(T, K, rules, c, idx=None):
    cand = rules if idx is None else idx.get((c[0], c[1], c[2]), ())
    for r in cand:
        if not r.get("aff"):
            c2 = try_rule(r, c)
            if c2 is not None:
                return c2, "jump"
    for r in cand:
        if r.get("aff"):
            c2 = try_arule(r, c)
            if c2 is not None:
                return c2, "jump"
    c2 = chain(T, K, c)
    if c2 is not None:
        return c2, "chain"
    res = bmove(T, K, c)
    return res, "block"


def table(m):
    """(q, bit) -> (write, +1/-1, next) or None, states numbered from 0."""
    mc = Machine.parse(m)
    T = {}
    for s in range(mc.n):
        for y in (0, 1):
            t = mc.table[s][y]
            T[(s, y)] = None if t is None else (t[0], 1 if t[1] == 1 else -1, t[2])
    return T


def mirror_run(m, K, w, rules, max_moves):
    """The Lean run `TM.MR.runC`, in Python: (moves until the halt or None, counts of each kind of move)."""
    T = table(m)
    idx = {}
    for r in rules:
        idx.setdefault((r["q"], r["d"], r["car"]), []).append(r)
    c = (0, 1, (0,) * (w * K), [], [])
    kinds = {"jump": 0, "chain": 0, "block": 0}
    for n in range(1, max_moves + 1):
        res, kind = mstep(T, K, rules, c, idx)
        kinds[kind] += 1
        if res == "halt":
            return n, kinds
        if res == "stuck":
            return None, kinds
        c = res
    return None, kinds


# ---------------------------------------------------------------------------------------------------- Lean text
def lword(wd):
    return word(list(wd))


def lean_rule(i, r):
    def side(ws):
        return "[" + ", ".join(f"({lword(wd)}, .{'c' if c[0] == 'c' else 'v'} {c[1]})" for wd, c in ws) + "]"
    vs = "[" + ", ".join(f"⟨{a}, {b}, {c}⟩" for a, b, c in r["vars"]) + "]"
    return (f"def rule{i} : MR.Rule St :=\n"
            f"  ⟨St.{STATES[r['q']]}, .{'R' if r['d'] == 1 else 'L'}, {lword(r['car'])},\n"
            f"   {side(r['lw'])}, {'true' if r['lb'] else 'false'},\n"
            f"   {side(r['rw'])}, {'true' if r['rb'] else 'false'},\n"
            f"   {vs}⟩\n")


def lean_arule(i, r):
    def side(ws):
        return "[" + ", ".join(f"({lword(wd)}, .{'c' if c[0] == 'c' else 'v'} {c[1]})" for wd, c in ws) + "]"
    nv = len(r["mins"])
    args = " ".join(f"(ns.getD {v} 0)" for v in range(nv))
    call = f"r{i}_pow k {args}"

    def proj(e, v):
        if nv == 1:
            return e
        return f"({e})" + ".2" * v + (".1" if v < nv - 1 else "")
    fin = "[" + ", ".join(f"{proj(call, v)} + {r['mins'][v]}" for v in range(nv)) + "]"
    ctr = "[" + ", ".join(f"({v}, {c})" for v, c in r["ctr"]) + "]"
    return (f"def arule{i} : MR.ARule St :=\n"
            f"  ⟨St.{STATES[r['q']]}, .{'R' if r['d'] == 1 else 'L'}, {lword(r['car'])},\n"
            f"   {side(r['lw'])}, {'true' if r['lb'] else 'false'},\n"
            f"   {side(r['rw'])}, {'true' if r['rb'] else 'false'},\n"
            f"   {r['mins']}, {ctr},\n"
            f"   fun k ns => {fin}⟩\n")


def lean_aok(i, r):
    nv = len(r["mins"])
    args = " ".join(f"(ns.getD {v} 0)" for v in range(nv))
    hs = " ".join("hc" + ".2" * j + ".1" for j in range(len(r["ctr"])))
    return (f"theorem aok{i} : MR.ARuleOK trans arule{i} := by\n"
            f"  intro k ns L R hc\n"
            f"  obtain ⟨t, -, h⟩ := r{i}_iter k {args} {hs} L R\n"
            f"  exact ⟨t, h⟩\n")


def lean_ok(i, r):
    nv = len(r["vars"])
    args = " ".join(f"(ns.getD {v} 0)" for v in range(nv))
    return (f"theorem ok{i} : MR.RuleOK trans rule{i} := by\n"
            f"  intro k ns L R\n"
            f"  obtain ⟨t, -, h⟩ := r{i}_iter k {args} L R\n"
            f"  exact ⟨t, h⟩\n")


def halt_file(m, ns, K, w, rules, moves, kernel, kinds, steps):
    names = [i for i, r in rules if not r.get("aff")]
    anames = [i for i, r in rules if r.get("aff")]
    body = []
    for i, r in rules:
        if r.get("aff"):
            body.append(lean_arule(i, r))
            body.append(lean_aok(i, r))
        else:
            body.append(lean_rule(i, r))
            body.append(lean_ok(i, r))
    lst = "[" + ", ".join(f"rule{i}" for i in names) + "]"
    alst = "[" + ", ".join(f"arule{i}" for i in anames) + "]"
    ok = "⟨" + ", ".join(f"ok{i}" for i in names) + ", trivial⟩" if names else "trivial"
    aok = "⟨" + ", ".join(f"aok{i}" for i in anames) + ", trivial⟩" if anames else "trivial"
    how = "by decide +kernel" if kernel else "by native_decide"
    doc = (f"# {m} halts\n\n"
           f"Generated by `tools/py/bbtools/rleaccel_halt.py` (block size {K}, {w} carried block(s)); do not edit by "
           f"hand.  The checked macro run of `tools/lean/TM/MacroRun.lean` reaches the halting transition in "
           f"{moves} moves ({kinds['jump']} rule jumps, {kinds['chain']} chain steps, {kinds['block']} block "
           f"moves); the Python run counted about 10^{steps:.1f} machine steps.  The rules are the theorems of "
           f"`Rules.lean`; the run is one evaluation ({'the kernel' if kernel else '`native_decide`, which also trusts Lean' + chr(39) + 's compiler'}).")
    return (f"import Rules\nimport TM.MacroRun\n\n/-!\n{doc}\n-/\n\nnamespace {ns}\n\nopen TM\n\n"
            "set_option maxRecDepth 100000\nset_option linter.unusedVariables false\n\n"
            + "\n".join(body) +
            f"\n/-- The rules the run may jump with. -/\ndef rules : List (MR.Rule St) := {lst}\n\n"
            f"theorem rules_ok : MR.AllOK trans rules := {ok}\n\n"
            f"/-- The affine rules. -/\ndef arules : List (MR.ARule St) := {alst}\n\n"
            f"theorem arules_ok : MR.AllAOK trans arules := {aok}\n\n"
            f"/-- The checked macro run reaches the halting transition (one evaluation). -/\n"
            f"theorem run_halts : MR.runC trans {K} {LRUN_FUEL} rules arules {moves} (MR.start St.A {w * K}) = true := {how}\n\n"
            f"/-- **The machine halts from blank tape.** -/\n"
            f"theorem halts : HaltsFromBlank := by\n"
            f"  have h := MR.runC_sound trans {K} {LRUN_FUEL} rules arules rules_ok arules_ok {moves} _ run_halts\n"
            f"  rwa [MR.start_toCfg] at h\n\n"
            f"end {ns}\n\n#print axioms {ns}.halts\n")


# ---------------------------------------------------------------------------------------------------- driver
def certify(m, ka, max_macro, outdir, ns="M", affine="exp", kernel=False, max_moves=None, log=print, exclude=(),
            plain=PLAIN_MOVES):
    """Run, write Machine.lean, Rules.lean, Halt.lean in outdir.  Returns a summary dict.  `exclude`: rule numbers
    to leave out (with the rules built on them); the run takes plain moves through those cycles.  If the run without
    any rule reaches the halt within `plain` moves, no rule is used (rule proofs can cost minutes each in Lean, a
    plain move about 20 microseconds natively)."""
    k, w = parse_k(ka)
    s = RecSim(m, k, back=w, record=True, affine=affine)
    s.run(max_macro)
    if not s.halted:
        raise CertFail("no halt within %d macro steps (%s)" % (max_macro, s.nonhalt or s.overflow or "open"))
    if plain:
        moves, kinds = mirror_run(m, k, w, [], plain)
        if moves is not None:
            exclude = tuple(range(len(s.proofs)))
            max_moves = max(max_moves or 0, plain)
    wr = Writer(s)
    texts = []
    for i, proof in enumerate(s.proofs):     # Writer.all, leaving out the excluded rules (and rules built on them)
        if i in exclude:
            wr.failed[i] = "excluded"
            continue
        try:
            txt = wr.rule(i, proof)
        except LeanFail as e:
            wr.failed[i] = str(e)
            continue
        wr.index[id(proof[0])] = i
        texts.append(wr.out + [txt])
        wr.out = []
    rules, skipped = [], dict(wr.failed)
    for i, proof in enumerate(s.proofs):
        if i in wr.failed:
            continue
        try:
            rules.append((i, rule_data(wr, proof)))
        except CertFail as e:
            skipped[i] = str(e)
    moves, kinds = mirror_run(m, k, w, [r for _, r in rules], max_moves or 50 * s.nmacro + 10000)
    if moves is None:
        raise CertFail("the checked run does not reach the halt (%r; rules skipped: %r)" % (kinds, skipped))
    used = rules     # all; unused rules cost nothing but their proof
    steps = math.log10(max(s.steps, 1))
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, "Machine.lean"), "w") as f:
        f.write(machine_lean(m, ns))
    body = "\n".join("\n".join(p) for p in texts)
    head = (f"import Machine\nimport TM.MacroRules\n\n/-! Rules of {m} proved by rleaccel_rec.py (K = {ka}, "
            f"{s.nmacro} macro steps); generated by tools/py/bbtools/rleaccel_halt.py, do not edit by hand. -/\n\n"
            f"namespace {ns}\n\nopen TM\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
            "set_option linter.unusedVariables false\n\n")
    with open(os.path.join(outdir, "Rules.lean"), "w") as f:
        f.write(head + body + f"\nend {ns}\n")
    with open(os.path.join(outdir, "Halt.lean"), "w") as f:
        f.write(halt_file(m, ns, k, w, used, moves, kernel, kinds, steps))
    out = dict(machine=m, K=ka, macro=s.nmacro, log10steps=round(steps, 2), rules=len(s.proofs),
               used=len(used), skipped=skipped, moves=moves, kinds=kinds)
    log(out)
    return out


def check(outdir, lean=None, leanlib=None):
    """Compile Machine.lean, Rules.lean, Halt.lean against tools/lean/out; returns (ok, output)."""
    here = os.path.dirname(os.path.abspath(__file__))
    tl = os.path.join(os.path.dirname(os.path.dirname(here)), "lean")
    lean = lean or os.environ.get("LEAN", "lean")
    leanlib = leanlib or os.environ.get("LEANLIB") or os.path.join(
        os.path.dirname(os.path.dirname(os.path.realpath(subprocess.check_output(["which", lean]).decode().strip()))),
        "lib", "lean")
    env = dict(os.environ, LEAN_PATH=f"{leanlib}:{os.path.join(tl, 'out')}:{outdir}")
    out = ""
    for f in ("Machine", "Rules", "Halt"):
        r = subprocess.run([lean, f + ".lean", "-o", f + ".olean"], cwd=outdir, env=env, capture_output=True,
                           text=True)
        out += r.stdout + r.stderr
        if r.returncode:
            return False, out
    return True, out


def main(argv):
    flags = [a for a in argv if a.startswith("--")]
    args = [a for a in argv if not a.startswith("--")]
    if len(args) < 4:
        sys.exit(__doc__)
    affine = "exp"
    for f in flags:
        if f.startswith("--affine="):
            affine = f.split("=", 1)[1]
    excl, mm, pl = (), None, PLAIN_MOVES
    for f in flags:
        if f.startswith("--exclude="):
            excl = tuple(int(x) for x in f.split("=", 1)[1].split(",") if x)
        if f.startswith("--max-moves="):
            mm = int(float(f.split("=", 1)[1]))
        if f.startswith("--plain="):
            pl = int(float(f.split("=", 1)[1]))
    m, ka, nmac, outdir = args[0], args[1], int(float(args[2])), args[3]
    ns = args[4] if len(args) > 4 else "M"
    try:
        certify(m, ka, nmac, outdir, ns, affine=affine, kernel="--kernel" in flags, exclude=excl, max_moves=mm,
                plain=pl)
    except CertFail as e:
        sys.exit("no certificate: %s" % e)
    if "--check" in flags:
        ok, out = check(outdir)
        print(out[-3000:])
        print("LEAN OK" if ok else "LEAN FAILED")
        sys.exit(0 if ok else 1)


if __name__ == "__main__":
    sys.set_int_max_str_digits(0)
    main(sys.argv[1:])
