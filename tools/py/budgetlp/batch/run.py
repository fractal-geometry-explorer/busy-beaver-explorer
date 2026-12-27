"""Batch run of budgetlp over the holdouts' counter maps (brainstorm-50-dec23 item 16).

For every map in `specs.py`:
  1. read the Lean definition and split it into guarded affine rules (`symexec.extract`);
  2. run the map from its start state with our own evaluator and check that the rules reproduce every step;
  3. optionally (`--lean`) ask Lean itself for `map(state)` at those states and compare;
  4. for each residue modulus N, build a budgetlp `System` (one control per shape and residue class of its
     counters mod N) and ask `synthesize` for a potential that every rule keeps, that holds at a point of the
     orbit and that excludes every halting (and every uncovered) case;
  5. if there is none, ask the same for each halting case alone, and record the conflict `explain` reports.

usage (from tools/py):  python3 -m budgetlp.batch.run [--only SUBSTR] [--lean] [--mods 1,2,3] [--out DIR] [-j 4]
"""
import argparse
import contextlib
import glob
import io
import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import traceback
from fractions import Fraction
from math import gcd

from ..lin import Lin, Cons, ONE, fmt
from ..rules import System, Rule as BRule, synthesize, verify, explain
from .leanmap import Module, Parser, tokenize, Evaluator, IntOps, Unsupported, NoMatch, show, C
from .symexec import extract, classify_result, Shapes, tighten, lcm, _untuple

HERE = os.path.dirname(os.path.abspath(__file__))
HOLDOUTS = os.environ.get("BUDGETLP_HOLDOUTS") or os.path.normpath(
    os.path.join(HERE, "..", "..", "..", "..", "holdouts"))
SKIP_FILES = ("Machine.lean", "Blank.lean", "Rules.lean", "RSimRun.lean", "RSimLong.lean")


def load_module(machine, first=None):
    d = os.path.join(HOLDOUTS, machine, "lean")
    files = [p for p in sorted(glob.glob(d + "/*.lean"))
             if os.path.basename(p) not in SKIP_FILES or os.path.basename(p) == first]
    if first:  # definitions of this file win over same-named ones elsewhere
        files.sort(key=lambda p: os.path.basename(p) != first)
    return Module(files)


# ------------------------------------------------------------------------------------------- concrete orbit
def concrete_orbit(M, spec, steps):
    """[(label, leaves, raw args)] for the first `steps` states, and how it ended."""
    ev = Evaluator(M, IntOps(), max_depth=400)
    d = M.get(spec["entry"])
    SH = Shapes(M)
    sty = SH.parse_type(d.params[0][1]) if len(d.params) == 1 else ("prod", [SH.parse_type(t) for _, t in d.params])
    start = ev.ev(Parser(tokenize(spec["start"])).parse_all(), {})
    out = []
    cur = start
    end = "running"
    for _ in range(steps):
        lab, leaves = SH.classify(sty, cur)
        args = [cur] if len(d.params) == 1 else _untuple(cur, len(d.params))
        try:
            res_raw = ev.call(spec["entry"], args, top=True)
            res = classify_result(SH, sty, res_raw, None, ("halt", "stuck", "small"), len(d.params))
        except NoMatch:
            res_raw, res = None, ("bad", "nomatch")
        out.append((lab or "s", leaves, args, res_raw))
        if res[0] == "bad":
            end = "bad:" + res[1]
            break
        # rebuild the state value from the result
        cur = rebuild(SH, sty, res_raw)
    return out, end, sty


def rebuild(SH, sty, out):
    """The next state value from a raw result (strip some / ok, drop extra components)."""
    from .leanmap import mk_tuple
    if isinstance(out, tuple) and out and out[0] == "C":
        if out[1] == "some" and sty[0] != "option":
            out = out[2][0]
        elif out[1] in ("ok", "ev", "to") and sty[0] != "ind":
            out = mk_tuple(list(out[2]))
    try:
        SH.classify(sty, out)
        return out
    except Unsupported:
        items, cur = [], out
        while isinstance(cur, tuple) and cur and cur[0] == "T":
            items.append(cur[1])
            cur = cur[2]
        items.append(cur)
        return mk_tuple(items[:len(sty[1])])


def rule_applies(r, env):
    if not all(c.holds(env) for c in r.cons):
        return False
    return all(env[v] % m == res for v, (m, res) in r.know.items())


def check_rules_on_orbit(rules, shapes, orbit, end):
    """Every orbit step is reproduced by exactly the rules that apply. Returns (ok, message)."""
    for i, (lab, leaves, _, _) in enumerate(orbit):
        env = dict(zip(shapes[lab], leaves))
        app = [r for r in rules if r.src == lab and rule_applies(r, env)]
        if not app:
            return False, "step %d: no rule applies at %s %s" % (i, lab, leaves)
        last = i == len(orbit) - 1
        for r in app:
            if r.kind == "bad":
                if not (last and end.startswith("bad")):
                    return False, "step %d: a bad rule applies at %s %s" % (i, lab, leaves)
            else:
                if last:
                    if end.startswith("bad"):
                        return False, "step %d: an ok rule applies where the map stops" % i
                    continue
                nlab, nleaves = orbit[i + 1][0], orbit[i + 1][1]
                got = [int(u.value(env)) if isinstance(u, Lin) else u for u in r.upd]
                if r.dst != nlab or got != list(nleaves):
                    return False, "step %d: rule gives %s %s, map gives %s %s" % (i, r.dst, got, nlab, nleaves)
    return True, "%d steps" % len(orbit)


# ---------------------------------------------------------------------------------------------- Lean check
def lean_literal(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if v[0] == "C":
        if not v[2]:
            return "none" if v[1] == "none" else "." + v[1]
        if v[1] == "some":
            return "(some %s)" % lean_literal(v[2][0])
        return "(.%s %s)" % (v[1], " ".join(lean_literal(a) for a in v[2]))
    if v[0] == "T":
        return "(%s, %s)" % (lean_literal(v[1]), lean_literal(v[2]))
    raise ValueError(v)


def closure_text(M, entry):
    """The raw Lean text of `entry` and everything it uses that we can see (defs, inductives, structures)."""
    order, seen = [], set()

    def ids_of(text):
        return set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", text))

    def visit(key):
        if key in seen or key not in M.raw:
            return
        seen.add(key)
        text = M.raw[key][1]
        head = text.split(":=")[0] if key.startswith(("inductive", "structure")) else text
        for n in sorted(ids_of(head)):
            for k in ("inductive " + n, "structure " + n):
                visit(k)
        if not key.startswith(("inductive", "structure")):
            d = M.get(key)
            for n in sorted(called_names(d)):
                visit(n)
        order.append(key)

    visit(entry)
    parts = []
    for k in order:
        text = M.raw[k][1].rstrip()
        if k.startswith("inductive") and "Repr" not in text:
            text += "\nderiving instance Repr for %s" % k.split()[1]
        if k.startswith("inductive") and "DecidableEq" not in text:
            text += "\nderiving instance DecidableEq for %s" % k.split()[1]
        parts.append(text)
    return "\n\n".join(parts)


def called_names(d):
    out = set()

    def walk(e):
        if isinstance(e, tuple):
            if e and e[0] == "id":
                out.add(e[1])
                out.add(e[1].split(".")[-1])
                out.add(e[1].split(".")[0])
            for x in e[1:]:
                walk(x)
        elif isinstance(e, list):
            for x in e:
                walk(x)

    if d.clauses is None:
        walk(d.body)
    else:
        for pats, body in d.clauses[1]:
            walk(body)
    return out


def lean_check(M, spec, orbit, workdir):
    """Ask Lean for entry(state) at each orbit state; compare with our evaluator. (ok, message)."""
    src = ["set_option maxRecDepth 100000", "namespace BLCheck", closure_text(M, spec["entry"])]
    d = M.get(spec["entry"])
    struct = d.params[0][1] if len(d.params) == 1 and d.params[0][1] in M.structs else None
    drop = {n for n, _ in M.structs[struct]} if struct else set()
    expect = []
    for lab, leaves, args, raw in orbit:
        if raw is None:
            continue
        lits = [lean_literal(a) for a in args]
        if struct:  # a structure argument: anonymous constructor
            items, cur = [], args[0]
            while isinstance(cur, tuple) and cur and cur[0] == "T":
                items.append(cur[1])
                cur = cur[2]
            lits = ["⟨%s⟩" % ", ".join(lean_literal(x) for x in items + [cur])]
        src.append('#eval IO.println ("@@ " ++ (repr (%s %s)).pretty 1000000)' % (spec["entry"], " ".join(lits)))
        expect.append(show(raw))
    src.append("end BLCheck")
    path = os.path.join(workdir, "BLCheck.lean")
    open(path, "w").write("\n\n".join(src) + "\n")
    p = subprocess.run(["lean", path], capture_output=True, text=True, timeout=600)
    if p.returncode != 0:
        return None, "lean failed: " + (p.stdout + p.stderr).strip().split("\n")[0][:200]
    got = []
    for chunk in p.stdout.split("@@ ")[1:]:
        toks = re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*|\d+", chunk)
        toks = [t.split(".")[-1] for t in toks]
        got.append([t for t in toks if t not in drop])
    if len(got) != len(expect):
        return None, "lean printed %d values, expected %d" % (len(got), len(expect))
    for i, (g, e) in enumerate(zip(got, expect)):
        if len(g) != len(e) or any(x != y and y != "?" for x, y in zip(g, e)):  # "?" = a value we skipped
            return False, "state %d: Lean %s, ours %s" % (i, " ".join(g)[:80], " ".join(e)[:80])
    return True, "%d states agree with Lean" % len(expect)


# ------------------------------------------------------------------------------------------ System building
def ctl_name(shape, res):
    return shape if not res else "%s[%s]" % (shape, ",".join(map(str, res)))


def expand(rule, N):
    """The residue instances of a rule at modulus N: [(src residues, dst residues or None, guard rows)]."""
    vs = rule.vars
    mods = []
    for v in vs:
        m, _ = rule.know.get(v, (1, 0))
        need = lcm(m, N)
        if rule.kind == "ok":
            for u in rule.upd:
                if isinstance(u, Lin) and u[v] != 0:
                    D = 1
                    for k in list(u.vars()) + [ONE]:
                        D = lcm(D, u[k].denominator)
                    a = int(u[v] * D)
                    M_ = D * N
                    need = lcm(need, M_ // gcd(a, M_))
        mods.append(need)
    total = 1
    for m in mods:
        total *= m
    if total > 400000:
        raise Unsupported("too many residue combinations (%d)" % total)
    seen = {}
    ranges = []
    for v, m in zip(vs, mods):
        km, kr = rule.know.get(v, (1, 0))
        ranges.append([x for x in range(m) if x % km == kr])
    for combo in itertools.product(*ranges):
        src = tuple(x % N for x in combo)
        dst = None
        if rule.kind == "ok":
            env = dict(zip(vs, combo))
            dst = []
            for u in rule.upd:
                val = u.value(env) if isinstance(u, Lin) else Fraction(u)
                if val.denominator != 1:
                    dst = "frac"
                    break
                dst.append(int(val) % N)
            if dst == "frac":
                continue
            dst = tuple(dst)
        seen.setdefault((src, dst), None)
    out = []
    for (src, dst) in seen:
        know = dict(rule.know)
        for v, s in zip(vs, src):
            m, r = know.get(v, (1, 0))
            L = lcm(m, N)
            cands = [x for x in range(L) if x % m == r and x % N == s]
            if not cands:
                break
            know[v] = (L, cands[0])
        else:
            rows = tighten(rule.cons, know)
            if rows is not None:
                out.append((src, dst, rows))
    return out


def build_system(shapes, rules, N):
    allvars = [v for s in shapes for v in shapes[s]]
    controls, insts, bads = [], [], []
    for s in shapes:
        for res in itertools.product(range(N), repeat=len(shapes[s])):
            controls.append(ctl_name(s, res if N > 1 else ()))
    S = System(allvars, mod=1, controls=controls)
    used = set()
    for i, r in enumerate(rules):
        for src, dst, rows in expand(r, N):
            sc = ctl_name(r.src, src if N > 1 else ())
            used.add(sc)
            if r.kind == "bad":
                bads.append((i, sc, rows))
                continue
            dc = ctl_name(r.dst, dst if N > 1 else ())
            used.add(dc)
            upd = {v: Lin.const(0) for v in allvars}
            for v, u in zip(shapes[r.dst], r.upd):
                upd[v] = Lin.lift(u)
            S.rules.append(BRule("r%d%s" % (i, "" if N == 1 else "@" + ",".join(map(str, src)) + ">" +
                                          ",".join(map(str, dst))), sc, dc, rows, upd, [], None))
    for s in shapes:
        own = set(shapes[s])
        for res in itertools.product(range(N), repeat=len(shapes[s])):
            c = ctl_name(s, res if N > 1 else ())
            for v in allvars:
                if v in own:
                    S.fact(Lin.var(v) >= 0, name="%s>=0" % v, control=c, assume=True)
                else:
                    S.fact(Cons(Lin.var(v), "=="), name="%s==0" % v, control=c, assume=True)
    return S, bads


def loc_of(shapes, N, lab, leaves):
    return (ctl_name(lab, tuple(x % N for x in leaves) if N > 1 else ()), ())


def budget_value(B, shapes, N, lab, leaves):
    env = {v: 0 for s in shapes for v in shapes[s]}
    env.update(zip(shapes[lab], leaves))
    return B.at(loc_of(shapes, N, lab, leaves)).value(env)


def quiet(f, *a, **k):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        r = f(*a, **k)
    return r, buf.getvalue()


def budget_text(B, shapes, N):
    slopes = {v: B.a[v] for v in B.a if B.a[v] != 0}
    offs = {}
    for k, c in B.c.items():
        offs[str(k[0] if isinstance(k, tuple) else k)] = str(c)
    return {"slopes": {v: str(x) for v, x in slopes.items()}, "offsets": offs}


def run_spec(spec, mods, steps, use_lean, time_limit, workdir):
    t0 = time.time()
    R = {"machine": spec["m"], "entry": spec["entry"], "file": spec.get("file", ""), "start": spec["start"],
         "note": spec.get("note", "")}
    M = load_module(spec["m"], spec.get("file"))
    shapes, sty, rules = extract(M, spec["entry"])
    for shape, mk in spec.get("bad_extra", []):  # halting regions of a total map: shape, counters -> [Cons]
        from .symexec import Rule as SRule
        rules.append(SRule(shape, shapes[shape], mk([Lin.var(v) for v in shapes[shape]]), {}, "bad",
                           label="halt"))
    R["rules"] = len(rules)
    R["bad_rules"] = sum(r.kind == "bad" for r in rules)
    R["bad_labels"] = sorted({r.label for r in rules if r.kind == "bad"})
    R["shapes"] = {s: v for s, v in shapes.items()}
    orbit, end, _ = concrete_orbit(M, spec, steps)
    R["orbit_steps"], R["orbit_end"] = len(orbit), end
    ok, msg = check_rules_on_orbit(rules, shapes, orbit, end)
    R["rules_vs_map"] = [ok, msg]
    if use_lean:
        try:
            R["lean_vs_map"] = list(lean_check(M, spec, orbit[:spec.get("lean_states", 120)], workdir))
        except Exception as e:  # noqa: BLE001
            R["lean_vs_map"] = [None, "lean check error: %r" % (e,)]
    if not ok:
        R["status"] = "export-mismatch"
        return R
    if end.startswith("bad"):  # the run itself reaches a halting or uncovered case: nothing to look for
        R["status"] = "orbit-leaves-map"
        R["why"] = "the orbit from the start state reaches a case marked %s at step %d" % (end[4:], len(orbit) - 1)
        R["rule_text"] = [repr(r) for r in rules][:400]
        return R
    # start point for the budget: late in the orbit, while the numbers are small
    k0 = 0
    for i, (lab, leaves, _, _) in enumerate(orbit[:spec.get("init_max", 80)]):
        if max(leaves, default=0) < 10 ** 9:
            k0 = i
    R["init_step"] = k0
    R["tries"] = []
    conj_cap = spec.get("conj_cap", 6000)
    found = None
    for N in mods:
        t1 = time.time()
        try:
            S, bads = build_system(shapes, rules, N)
        except Unsupported as e:
            R["tries"].append({"N": N, "result": "skipped: %s" % e})
            continue
        if len(S.rules) > spec.get("max_instances", 2500):
            R["tries"].append({"N": N, "result": "skipped: %d rule instances" % len(S.rules)})
            continue
        bad = [(sc, None, rows) for (_, sc, rows) in bads]
        lab, leaves = orbit[k0][0], orbit[k0][1]
        env = {v: 0 for v in S.vars}
        env.update(zip(shapes[lab], leaves))
        init = [(loc_of(shapes, N, lab, leaves), env)]
        try:
            B, log = quiet(synthesize, S, bad=bad, init=init, time_limit=time_limit, verbose=False,
                           allow_empty=True)
        except Exception as e:  # noqa: BLE001
            R["tries"].append({"N": N, "result": "error: %r" % (e,), "instances": len(S.rules)})
            continue
        entry = {"N": N, "instances": len(S.rules), "controls": len(S.controls), "bad_regions": len(bad),
                 "seconds": round(time.time() - t1, 1)}
        if B is None:
            entry["result"] = "none"
            # which halting cases can be excluded one at a time?
            if True:
                per = {}
                for i in sorted({b[0] for b in bads}):
                    sub = [(sc, None, rows) for (j, sc, rows) in bads if j == i]
                    try:
                        Bi, _ = quiet(synthesize, S, bad=sub, init=init, time_limit=time_limit / 4, verbose=False,
                                           allow_empty=True)
                    except Exception:  # noqa: BLE001
                        Bi = None
                    per[i] = Bi is not None
                entry["bad_rules_excluded_alone"] = [i for i, v in per.items() if v]
                entry["bad_rules_not_excluded"] = [i for i, v in per.items() if not v]
            # several potentials together: each one is found with the earlier ones as hypotheses
            ids = sorted({b[0] for b in bads})
            if 1 < len(ids) and len(ids) * len(S.rules) <= conj_cap:
                hyps, left, progress = [], list(ids), True
                while left and progress:
                    progress = False
                    for i in list(left):
                        sub = [(sc, None, rows) for (j, sc, rows) in bads if j == i]
                        try:
                            Bi, _ = quiet(synthesize, S, bad=sub, init=init, time_limit=time_limit / 4,
                                          verbose=False, allow_empty=True, hyps=tuple(hyps))
                        except Exception:  # noqa: BLE001
                            Bi = None
                        if Bi is not None:
                            Bi.name = "B%d" % len(hyps)
                            hyps.append(Bi)
                            left.remove(i)
                            progress = True
                entry["conjunction_excludes"] = [i for i in ids if i not in left]
                entry["conjunction_leaves"] = left
                if not left:
                    okv, rep = verify(S, hyps, bad=bad, init=init, quiet=True, allow_empty=True)
                    viol = None
                    for i, (lab2, leaves2, _, _) in enumerate(orbit):
                        if i >= k0 and any(budget_value(Bh, shapes, N, lab2, leaves2) < 0 for Bh in hyps):
                            viol = i
                            break
                    entry.update(result="conjunction", verified_exact=bool(okv), orbit_violation=viol,
                                 budget_str="\n".join(str(Bh)[:1500] for Bh in hyps),
                                 holds_from_start=all(budget_value(Bh, shapes, N, l2, lv2) >= 0
                                                      for (l2, lv2, _, _) in orbit[:k0 + 1] for Bh in hyps))
                    found = found or (N, hyps)
        else:
            entry["result"] = "budget"
            entry["budget"] = budget_text(B, shapes, N)
            entry["budget_str"] = str(B)[:3000]
            okv, rep = verify(S, [B], bad=bad, init=init, quiet=True, allow_empty=True)
            entry["verified_exact"] = bool(okv)
            # sanity on the concrete orbit
            viol = None
            for i, (lab2, leaves2, _, _) in enumerate(orbit):
                if i >= k0 and budget_value(B, shapes, N, lab2, leaves2) < 0:
                    viol = i
                    break
            entry["orbit_violation"] = viol
            entry["holds_from_start"] = all(budget_value(B, shapes, N, l2, lv2) >= 0 for (l2, lv2, _, _) in orbit[:k0 + 1])
            found = found or (N, B)
        R["tries"].append(entry)
        if B is not None or entry["result"] == "conjunction":
            break
    R["status"] = "budget" if found else "none"
    if not found and spec.get("explain", True):
        try:
            S, bads = build_system(shapes, rules, mods[0])
            bad = [(sc, None, rows) for (_, sc, rows) in bads]
            lab, leaves = orbit[k0][0], orbit[k0][1]
            env = {v: 0 for v in S.vars}
            env.update(zip(shapes[lab], leaves))
            _, log = quiet(explain, S, bad=bad, init=[(loc_of(shapes, mods[0], lab, leaves), env)], top=6)
            R["explain"] = log.strip().split("\n")[:10]
        except Exception as e:  # noqa: BLE001
            R["explain"] = ["explain failed: %r" % (e,)]
    R["rule_text"] = [repr(r) for r in rules][:400]
    R["seconds"] = round(time.time() - t0, 1)
    return R


def work(args):
    spec, mods, steps, use_lean, time_limit = args
    if isinstance(spec, int):  # an index into SPECS (specs hold functions, which do not pickle)
        from .specs import SPECS
        spec = SPECS[spec]
    with tempfile.TemporaryDirectory() as wd:
        try:
            return run_spec(spec, mods, steps, use_lean, time_limit, wd)
        except Unsupported as e:
            return {"machine": spec["m"], "entry": spec["entry"], "file": spec.get("file", ""),
                    "status": "not-expressible", "why": str(e),
                    "note": spec.get("note", ""), "start": spec.get("start", "")}
        except Exception as e:  # noqa: BLE001
            return {"machine": spec["m"], "entry": spec["entry"], "file": spec.get("file", ""),
                    "status": "error", "why": repr(e),
                    "trace": traceback.format_exc()[-1500:], "note": spec.get("note", ""),
                    "start": spec.get("start", "")}


def main():
    from .specs import SPECS
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", default="")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--mods", default="1,2,3,4,6")
    ap.add_argument("--steps", type=int, default=400)
    ap.add_argument("--time-limit", type=float, default=240)
    ap.add_argument("--out", default="")
    ap.add_argument("-j", type=int, default=4)
    ap.add_argument("--resume", action="store_true", help="skip the maps that already have a result in --out")
    a = ap.parse_args()
    mods = [int(x) for x in a.mods.split(",")]
    specs = [s for s in SPECS if a.only in s["m"] + "/" + s["entry"]]
    def cache(s):
        return os.path.join(a.out, "maps", "%s.%s.%s.json" % (s["m"], s.get("file", "").replace(".lean", ""),
                                                             s["entry"]))
    results = []
    if a.out:
        os.makedirs(os.path.join(a.out, "maps"), exist_ok=True)
        if a.resume:  # one result file per map; a rerun only does the maps that have none
            for s in list(specs):
                if os.path.exists(cache(s)):
                    results.append(json.load(open(cache(s))))
                    specs.remove(s)
    jobs = [(SPECS.index(s), mods, a.steps, a.lean, a.time_limit) for s in specs]

    def keep(r):
        results.append(r)
        if a.out:
            s = [x for x in SPECS if x["m"] == r["machine"] and x["entry"] == r["entry"]
                 and x.get("file", "") == r.get("file", x.get("file", ""))][0]
            tmp = cache(s) + ".tmp"
            json.dump(r, open(tmp, "w"), indent=1)
            os.replace(tmp, cache(s))
    if a.j > 1 and len(jobs) > 1:
        import multiprocessing as mp
        with mp.Pool(a.j) as pool:
            for r in pool.imap_unordered(work, jobs):
                print(r["machine"], r["entry"], r["status"], r.get("why", ""), flush=True)
                keep(r)
    else:
        for j in jobs:
            r = work(j)
            print(json.dumps({k: v for k, v in r.items() if k != "rule_text"}, indent=1)[:6000], flush=True)
            keep(r)
    results.sort(key=lambda r: (r["machine"], r["entry"]))
    if a.out:
        os.makedirs(a.out, exist_ok=True)
        json.dump(results, open(os.path.join(a.out, "results.json"), "w"), indent=1)
    return results


if __name__ == "__main__":
    main()
