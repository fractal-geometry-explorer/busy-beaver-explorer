"""bench.py: engine.py against gmpmap on the same work, map by map.

For each map: engine.py runs --seconds S from START; gmpmap then runs to the same step count n.  Prints both times,
the speed-up, and whether the two final checkpoints agree (n, state, labels, closest), which is one more end-to-end
check of the compiled map over a long stretch.

usage: python3 bench.py [SLUG ...] [--seconds S] [--jobs J] [--gmpmap PATH]
"""
import concurrent.futures as cf
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SWEEP = os.path.dirname(HERE)
sys.path.insert(0, SWEEP)
sys.path.insert(0, HERE)
sys.set_int_max_str_digits(0)
import difftest  # noqa: E402
import engine  # noqa: E402
import gmc  # noqa: E402


def one(slug, seconds, gm):
    d = tempfile.mkdtemp(prefix="gmpbench_")
    try:
        a, b = os.path.join(d, "py"), os.path.join(d, "c")
        os.makedirs(a)
        os.makedirs(b)
        gmb = os.path.join(d, slug + ".gmb")
        gmc.compile_slug(slug, gmb)
        t0 = time.time()
        subprocess.run([sys.executable, os.path.join(SWEEP, "engine.py"), "run", slug, "--seconds", str(seconds),
                        "--ckpt", a, "--every", "100000"], capture_output=True, check=True)
        tp = time.time() - t0
        ref = json.load(open(os.path.join(a, slug + ".json")))
        t0 = time.time()
        r = subprocess.run([gm, gmb, "run", "--ckpt", os.path.join(b, slug + ".json"), "--steps", str(ref["n"]),
                            "--every", "100000"], capture_output=True, text=True)
        tc = time.time() - t0
        if r.returncode:
            return slug, tp, tc, ref, "C exit %d: %s" % (r.returncode, r.stderr.strip()[:200])
        got = json.load(open(os.path.join(b, slug + ".json")))
        same = all(ref[k] == got[k] for k in ("n", "state", "labels", "closest", "closest_at", "result"))
        return slug, tp, tc, ref, "same" if same else "DIFFERENT"
    finally:
        shutil.rmtree(d, ignore_errors=True)


def main(argv):
    slugs, seconds, jobs, gm = [], 20.0, 3, ""
    it = iter(argv)
    for x in it:
        if x == "--seconds":
            seconds = float(next(it))
        elif x == "--jobs":
            jobs = int(next(it))
        elif x == "--gmpmap":
            gm = next(it)
        else:
            slugs.append(x)
    gm = difftest.build(gm)
    slugs = slugs or engine.slugs()
    print("| machine | n reached by engine.py in %gs | bits | gmpmap time | speed-up | end states |" % seconds)
    print("|---|---|---|---|---|---|")
    bad = 0
    with cf.ThreadPoolExecutor(jobs) as ex:
        for slug, tp, tc, ref, verdict in ex.map(lambda s: one(s, seconds, gm), slugs):
            bad += verdict != "same"
            print("| %s | %s | %d | %.2fs | %.1fx | %s |" % (engine.load(slug).MACHINE, engine.fmtn(ref["n"]),
                                                            ref["max_bits"], tc, tp / max(tc, 1e-3), verdict),
                  flush=True)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
