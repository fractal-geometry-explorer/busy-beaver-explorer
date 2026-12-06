"""difftest.py: the C engine (gmpmap + gmc.py bytecode) against the map modules run by Python, map by map.

For each module in tools/sweep/maps:
  1. orbit: the first N iterations from START as engine.py runs them (accel when the module has one) and again with
     plain `step`; every state, label and step count k must agree.  N is what Python does in --seconds (cap --orbit).
  2. eval: step, accel and margin on --random states made from orbit states with their integers replaced by random
     small, medium and huge values (tags kept, and tags swapped between positions that carry tags), including states
     outside the map's domain, where both must raise Stuck (or both fail).
  3. checkpoint: engine.py runs K steps to a JSON checkpoint, gmpmap resumes it for K more, and the result must equal
     engine.py's own 2K-step checkpoint (n, state, labels, closest), and the other way round.

usage: python3 difftest.py [SLUG ...] [--seconds S] [--orbit N] [--random R] [--seed X] [--gmpmap PATH] [--keep DIR]
Prints one line per map and a total; exit code 1 on any mismatch.
"""
import json
import os
import random
import shutil
import signal
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SWEEP = os.path.dirname(HERE)
sys.path.insert(0, SWEEP)
sys.path.insert(0, HERE)
sys.set_int_max_str_digits(0)

import engine  # noqa: E402
import gmc  # noqa: E402
from maps._common import Stuck  # noqa: E402

try:
    from gmpy2 import mpz
except ImportError:  # pragma: no cover
    mpz = int


def canon(v):
    if v is None:
        return "N"
    if isinstance(v, bool):
        return "T" if v else "F"
    if isinstance(v, str):
        return "'" + v + "'"
    if isinstance(v, tuple):
        return "(" + ",".join(canon(x) for x in v) + ")"
    if isinstance(v, int) or type(v).__name__ == "mpz":
        return format(int(v), "x")
    if isinstance(v, float):
        raise ValueError("float value")
    raise ValueError("cannot canon %r" % (v,))


def build(gmpmap_path):
    if gmpmap_path:
        return gmpmap_path
    out = os.path.join(tempfile.gettempdir(), "gmpmap_difftest")
    src = os.path.join(HERE, "gmpmap.c")
    if not os.path.exists(out) or os.path.getmtime(out) < os.path.getmtime(src):
        subprocess.run(["cc", "-O2", "-o", out, src, "-l:libgmp.so.10"], check=True, cwd=HERE)
    return out


def py_orbit(m, plain, seconds, cap):
    """Lines as gmpmap orbit prints them."""
    s = engine.to_mpz(m.START)
    n = 0
    lines = []
    acc = None if plain else getattr(m, "accel", None)
    t0 = time.time()
    for _ in range(cap):
        try:
            if acc:
                s2, k, lab = acc(s)
            else:
                s2, lab = m.step(s)
                k = 1
        except Stuck:
            lines.append("%x %s STUCK" % (n, canon(s)))
            break
        except Exception as e:  # noqa: BLE001
            lines.append("%x %s ERROR %s" % (n, canon(s), type(e).__name__))
            break
        lines.append("%x %s '%s' %x" % (n, canon(s), lab, int(k)))
        n += int(k)
        if s2 is None:
            lines.append("HALT")
            break
        s = s2
        if time.time() - t0 > seconds:
            break
    return lines


def norm_err(line):
    # error messages differ between Python and the VM; compare only that both failed
    i = line.find(" ERROR")
    return line[:i + 6] if i >= 0 else line


def run_orbit_c(gm, gmb, count, plain):
    args = [gm, gmb, "orbit", str(count)] + (["--plain"] if plain else [])
    r = subprocess.run(args, capture_output=True, text=True)
    if r.returncode:
        return ["EXIT %d %s" % (r.returncode, r.stderr.strip()[:200])]
    return r.stdout.splitlines()


def compare(a, b, what, out):
    bad = 0
    for i, (x, y) in enumerate(zip(a, b)):
        if norm_err(x) != norm_err(y):
            bad += 1
            if bad <= 3:
                out.append("  %s line %d:\n    py %s\n    c  %s" % (what, i, x[:300], y[:300]))
    if len(a) != len(b):
        bad += 1
        out.append("  %s: %d lines from Python, %d from C" % (what, len(a), len(b)))
    return bad


def random_states(m, orbit_states, R, rng):
    tagpos = {}
    for s in orbit_states:
        for i, x in enumerate(s):
            if not (isinstance(x, int) and not isinstance(x, bool)) and type(x).__name__ != "mpz":
                tagpos.setdefault(i, set()).add(x)
    out = []
    pool = orbit_states[: max(1, min(len(orbit_states), 2000))]
    for _ in range(R):
        s = list(rng.choice(pool))
        for i, x in enumerate(s):
            if i in tagpos:
                if rng.random() < 0.3:
                    s[i] = rng.choice(sorted(tagpos[i], key=repr))
                continue
            u = rng.random()
            if u < 0.5:
                s[i] = rng.randrange(0, 12)
            elif u < 0.75:
                s[i] = rng.randrange(0, 1000)
            elif u < 0.9:
                s[i] = rng.getrandbits(rng.randrange(20, 400))
            elif u < 0.95:
                s[i] = (1 << rng.randrange(1, 200)) + rng.randrange(-3, 4)
            else:
                s[i] = int(x) + rng.randrange(-2, 3)
        out.append(tuple(s))
    return out


class Slow(Exception):
    pass


def _alarm(signum, frame):
    raise Slow()


def py_eval(fn, s, limit=0.25):
    """fn(s) in canonical form; None when it takes longer than limit seconds (plain steps whose inner loop runs
    over a huge random number: those states are left out of the C comparison)."""
    old = signal.signal(signal.SIGALRM, _alarm)
    signal.setitimer(signal.ITIMER_REAL, limit)
    try:
        r = fn(engine.to_mpz(s))
    except Slow:
        return None
    except Stuck:
        return "STUCK"
    except Exception as e:  # noqa: BLE001
        return "ERROR " + type(e).__name__
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)
    if isinstance(r, tuple):
        r = tuple(int(x) if type(x).__name__ == "mpz" else x for x in r)
    return canon(r)


def eval_c(gm, gmb, fname, states):
    inp = "".join(canon(s) + "\n" for s in states)
    try:
        r = subprocess.run([gm, gmb, "eval", fname], input=inp, capture_output=True, text=True, timeout=600)
    except subprocess.TimeoutExpired:
        return ["TIMEOUT"] * len(states)
    if r.returncode:
        return ["EXIT %d %s" % (r.returncode, r.stderr.strip()[:200])] * len(states)
    return r.stdout.splitlines()


def ckpt_test(gm, gmb, slug, K, out):
    """engine.py K steps -> gmpmap K more == engine.py 2K; gmpmap K -> engine.py K more == the same."""
    d = tempfile.mkdtemp(prefix="gmpdt_")
    try:
        a, b, c = (os.path.join(d, x) for x in "abc")
        for x in (a, b, c):
            os.makedirs(x)
        engine.run(slug, steps=2 * K, ckpt=a, quiet=True)
        engine.run(slug, steps=K, ckpt=b, quiet=True)
        st_b = json.load(open(os.path.join(b, slug + ".json")))
        if st_b["result"] != "running" or st_b["n"] >= 2 * K:
            return 0  # finished or overshot (accel jumps): nothing to resume
        subprocess.run([gm, gmb, "run", "--ckpt", os.path.join(b, slug + ".json"), "--steps", str(2 * K)],
                       capture_output=True, check=True)
        subprocess.run([gm, gmb, "run", "--ckpt", os.path.join(c, slug + ".json"), "--steps", str(K)],
                       capture_output=True, check=True)
        engine.run(slug, steps=2 * K, ckpt=c, quiet=True)
        ref = json.load(open(os.path.join(a, slug + ".json")))
        bad = 0
        for name, p in (("py->c", b), ("c->py", c)):
            got = json.load(open(os.path.join(p, slug + ".json")))
            for key in ("n", "state", "labels", "closest", "closest_at", "result"):
                rv, gv = ref[key], got[key]
                if key == "state":
                    rv = [[k, v] for k, v in rv]
                    gv = [[k, v] for k, v in gv]
                if rv != gv:
                    bad += 1
                    out.append("  checkpoint %s: %s differs (py %s, got %s)" % (name, key, str(rv)[:120], str(gv)[:120]))
        return bad
    finally:
        shutil.rmtree(d, ignore_errors=True)


def main(argv):
    slugs, opts = [], {"--seconds": "20", "--orbit": "20000", "--random": "3000", "--seed": "1", "--gmpmap": "",
                       "--keep": "", "--ckpt-steps": "3000"}
    it = iter(argv)
    for x in it:
        if x in opts:
            opts[x] = next(it)
        else:
            slugs.append(x)
    gm = build(opts["--gmpmap"])
    if not slugs:
        slugs = engine.slugs()
    keep = opts["--keep"] or tempfile.mkdtemp(prefix="gmb_")
    os.makedirs(keep, exist_ok=True)
    total_bad = 0
    for slug in slugs:
        t0 = time.time()
        m = engine.load(slug)
        gmb = os.path.join(keep, slug + ".gmb")
        notes = []
        try:
            gmc.compile_slug(slug, gmb)
        except gmc.CompileError as e:
            print("%s COMPILE-FAIL %s" % (slug, e))
            total_bad += 1
            continue
        bad = 0
        counts = []
        orbit_states = []
        for plain in ((False, True) if hasattr(m, "accel") else (False,)):
            py = py_orbit(m, plain, float(opts["--seconds"]), int(opts["--orbit"]))
            n = sum(1 for x in py if x != "HALT")
            c = run_orbit_c(gm, gmb, n, plain)
            bad += compare(py, c, "orbit" + (" plain" if plain else ""), notes)
            counts.append(n)
            for line in py:
                parts = line.split(" ")
                if len(parts) >= 2 and parts[1].startswith("("):
                    pass
        # orbit states as Python tuples (from a plain re-run, cheap: first 2000)
        s = engine.to_mpz(m.START)
        for _ in range(2000):
            orbit_states.append(tuple(int(x) if type(x).__name__ == "mpz" else x for x in s))
            try:
                s2, _ = m.step(s)
            except Exception:  # noqa: BLE001
                break
            if s2 is None:
                break
            s = s2
        rng = random.Random(int(opts["--seed"]) * 1000003 + hash(slug) % 1000003)
        states = random_states(m, orbit_states, int(opts["--random"]), rng) + orbit_states[:500]
        nev = 0
        for fname in ("step", "accel", "margin"):
            fn = getattr(m, fname, None)
            if fn is None:
                continue
            pyr = [py_eval(fn, x) for x in states]
            sel = [(x, y) for x, y in zip(states, pyr) if y is not None]
            slow = len(states) - len(sel)
            cr = eval_c(gm, gmb, fname, [x for x, _ in sel])
            bad += compare([canon(x) + " -> " + y for x, y in sel],
                           [canon(x) + " -> " + y for (x, _), y in zip(sel, cr)], "eval " + fname, notes)
            nev += len(sel)
            if slow:
                notes.append("  eval %s: %d of %d random states left out (Python took over 0.25 s)" % (fname, slow, len(states)))
        cb = ckpt_test(gm, gmb, slug, int(opts["--ckpt-steps"]), notes)
        bad += cb
        total_bad += bad
        print("%s orbit %s eval %d ckpt %s mismatches %d (%.0fs)" % (
            slug, "/".join(map(str, counts)), nev, "ok" if not cb else "BAD", bad, time.time() - t0), flush=True)
        for x in notes:
            print(x)
    print("TOTAL mismatches %d over %d maps" % (total_bad, len(slugs)))
    return 1 if total_bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
